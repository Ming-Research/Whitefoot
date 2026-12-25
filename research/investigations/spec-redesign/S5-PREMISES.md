# Who gives each premise of the safety composition

`chaptersGiveSafety` (`proof/Whitefoot/SafetyProof.lean`) proves SAFE-1 to
SAFE-3 of one accepted program from `ChapterPremises`
(`proof/Whitefoot/SafetyPremises.lean`) and four open statements:
`OwnershipStepsProgress`, `CallStepsProgress`, `StepStaysCovered` and
`ChapterTwelveRaceFree`. This record says of each premise what gives it: a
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
the pieces and proves that they compose, and #1910 to #1914 prove a piece each:
formed code, rows, entries and returns, joins and headers, other strands. Two
other divisions were not taken. In one item for all of it the parts would
queue, one blocked part would hold back all of them, and one review would be
very large. With one item for the statements and two for the proofs, four of
the pieces would still queue in one item, while the five items read only each
other's statements and none waits for another.

## The premises

### Chapter 7: `OwnershipPremises`

Chapter 7's statements take `RealizesProgram`. The composition rebuilds it
(`codeRealizes`, by `viewsRealize`) from acceptance and two fields: `views`
(`ViewPremises`), that the two views describe one program read as typing
judged it, and `realizes` (`RealizesRest`), what no judgment of the views
gives. The rows of `views` are its fields. The rows of `realizes` are the
conjuncts of `RealizesProgram`; those that `viewsRealize` gives are no part of
the field.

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
| `realizes`, `entryTakesNothing` | the composition's entry takes nothing; an entry with parameters is #1824's, with the bound a range passed to it needs: its number of elements is a `u64`, since the entry's state names its length | #1824 |
| `realizes`, a site and `stepRealizes` at each running frame | the construct table's rows. `controlMatches` admits none of the controls `.overlap`, `.tail`, `.host`, `.input`, `.endExecution`, `.close`, `.create .frozen` and `.create .word` (below) | #1876 for `.host`, `.input` and `.endExecution`, #1889 for `.tail`, #1890 for `.overlap`; #1899 for `.close`, `.create .frozen` and `.create .word`; #1225 for the rows |
| `realizes`, `joinsTakeUnboundStarts` | the rows of a join | #1225 |
| `realizes`, `apartGround`, that a covering pair of entries was compared | `viewsRealize` (proved), from the function's row where it holds the two places apart without its requirements (`RowAloneSeparates`) | #1877, proved up to that limit; #1891 beyond it |
| `realizes`, `apartGround`, that the two paths' places do not overlap (`coveringPathsApart`) | `rowsApartHeld` of #814; #1877 takes this and the next row as one named premise, `CutEntriesApart` | #814 |
| `realizes`, `apartGround`, that both paths select a place and neither covers the other's range base (`coveringPathsApart`) | no statement | #1891 |
| `realizes`, `CreationsWalkTheirType`, `SharedStates`, `CapturesKept` | the rows of a creation, an atomic statement and a formation | #1225 |
| the objects atomic statements hold live (`StatementObjectsLiveTo` in `RunPremises`), which no field states | `reached_of_realizes` (proved), from `realizes`, `holds`, `constants`, `handles`, `walks` and `starts` | those fields |
| `realizes`, `LawfulCells` | L3's type property table; no statement of the model gives them | #1225 |
| `realizes`, that each value written has its type's shape (`fitsF`) | the construct table's rows: an enum's value carries no heap flag. A map's value has a shape only where its element type is an entry's (`TypeCells.entryType`), which `PropertyTable.lean` gives as `Option`; `LawfulCells` does not ask it | #1225 |
| `holds` | `ProvesHoldsOfCover` (L8, proved) from its three premises: `RunningCovered`, `LocalDerivationSound` and `QueryAgrees` (below) | #1880 |
| `constants` | L3's folded constants | #762 |
| `attempts` | `RowsAttemptTheirNode`: each access a row attempts, completed or stuck, is its node's next, and each selection whose operand is read took the variant its event names. `attempts_of_realized` gives it of the rows that complete without a claim; `stepRealizes` is true of a stuck row, so it does not follow from `realizes` there | #1225 |
| `headers` | `HeadersMatchTheirStatements`: an atomic statement's header is read-only as its handle is, and its guard's reads are the statement's; `controlMatches` compares neither | #1225 |
| `transfers`, `named`, `states`, `results`, `owners` | `transfersFollowTailCalls`, `programPlacesNamed`, `readOnlyStatesKept`, `resultsReceived` and `programReleasesOwners`, each decided on the bodies the reader gives; `states` also needs SHARE-2's judgment (`AtomicStmt.readOnlyWrites`) read on these bodies. `results` is false of a program whose expression statement drops a result of a type that is not primitive: the `expr_stmt` row of `Rows.lean` gives the call no destination, and has to give such a result a binding and its release first | #762; #1225 for the `expr_stmt` row |
| `invariantReads` | the bodies list each place the loops' invariants and the local invariants read, at a position of the node each is judged at (`InvariantReadsListed`). No execution makes these reads, a relation being erased, so nothing about a run gives them. A body that lists one where another arm's state counts too can refuse a program; it admits none | #762 |
| `counted` | every range that a machine reached from the start holds has a count that is a `u64` (`RangesCounted`), a machine that has ended and one where every strand waits or owes releases included. `ReferencesHeldAt` speaks only of a machine with a running frame, so a count added to `rangeHeldOk` is not enough by itself: the steps no running row takes are owed too. It rests on the exact words of a storage (#1879) | #814 |
| `handles`, `walks`, `starts`, `edges` | `RowsKeepHandles`, `ExitsWalkTheirType`, `StartsWalkTheirType` and `EdgeInputs`: the rows | #1225 |

`OwnershipStepsProgress` (open) concludes from these that no strand is stuck
for a reason of chapter 7's. `ownershipStepsProgress_of` gives it from
`RowStopsExcluded` (#1934), which is open; the reasons of handles
(`HandleStopsExcluded`), of releases (`ReleaseStopsExcluded`), the machine's
own and those of controls the relation does not admit are proved excluded.

### Chapter 9: `CallPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `realizes`, `NodeRealized` at each placed point | the construct table's rows | #1225 |
| `realizes`, `DestinationsRealized` | the same rows, with the nodes' paths read from one program | #1225, with #762's view |
| `structural` | `ControlCellsStructural`: the rows' continuations. `BodyView.numbered` is the structural graph's and a clause of `viewsAgree` | #1225; `numbered` #762 |
| `members` | `MembersRealized`: the rows' points inside a member and at its end. The witness reads both classes from a point of the source: `SourcePt.phase` is `memberReturnPhase` at a member's end, and a point where a member executes carries the caller its operands are read for (`SourcePt.caller`, set by `Site.entry`). The site alone does not tell: `SiteCode.siteAt` also gives it for the point that launches the run, which is no member's | #1225 for the rows, #762 for the classes |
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
| `laws`: `truth_variants`, `ranges`, `variants`, `variants_distinct`, `range_ordered`, `parts`, `const_bounds`, `const_names`, `int_no_referent`, `same_ty`, `same_ty_refl`, `steps_fields`, `steps_payloads` | L3's types and constants | #1880 |
| `laws`: `layout_stable`, `layout_apart`, `slots_apart`, `slot_outside`, `projection_slots` | L3's layouts | #1880 |
| `sound` | `DerivesSound`: L9's composition | #1205 |
| `ordered` | `SymCode.Ordered`: `piecesDescribe` gives it from the statements below. That each transfer is formed is a condition of acceptance (`unformedSteps`), and `codeFormed_of` gives `CodeFormed` from the two | #1881, from them |
| `noMember`, `describes` and `stops` | for an execution that reaches no parallel group: every arrival is a symbolic run's, and no strand is stuck for a reason of an operation's, one waiting at the guard of an atomic statement among them. `piecesDescribe` gives both from the statements below | #1881, from them |
| `inOrder` | the same for an execution that reaches a parallel group and runs its members in order on the strand that reached it. A member runs in an activation of its own at points the symbolic code does not name (`proof/Fixtures/OverlapStates.lean`) | #1915 |
| `overlapped` | the same for an execution that takes a group's permission | #893, once the owner has chosen what SAFE-2 says of it |

`DescribedRunsCovered` (L8, proved) then covers every ready strand, given
`StepStaysCovered` (L8, open).

### The pieces of `ordered` and `noMember`

`PiecesDescribe` (`proof/Whitefoot/DescribeStatements.lean`, proved as
`piecesDescribe`) concludes `SymCode.Ordered` and `DescribedKind NoMember`. It
takes the nine statements and the fields of `DescribePremises` that follow,
and nothing else.

| Premise | What it says or what gives it | Owner |
| --- | --- | --- |
| `StepStaysCovered` | the state of the next point covers an arrival a step reaches (L8, open) | #893 |
| `AcceptedCodeFormed` | the symbolic code of an accepted program is formed (proved, `acceptedCodeFormed` in `DescribeProof/Formed.lean`): `srcCode` orders its points, and acceptance asks that each transfer is formed | #1910 |
| `RowTakesActs` | a row executed is a symbolic run over the acts of its edge, each write apart from what another root reads (`PlaceApart`); a row that returns is at an end that names its value; a strand stuck for a reason of an operation's reached a site that is undefined; and the arguments of a call are evaluated by the acts before it (`CallsTake`) (open). `rowTakesActs_of_parts` proves it from `ExpressionsTakeActs`, `WritesTakeActs`, `FormsTakeActs` and `ReferencesSelect` | #1998, #2000, #2009, #2010: the parts |
| `ClauseReadsAvailable` | what the clauses of an entry, a return, a header and an invariant statement read is there (`ReadUse.available`, `ReadsHeld`), and each reference the clauses of a header, in both batches, and of an invariant statement read through points where the state records (`ReadSources`) (open). `clauseReadsAvailable_of_parts` proves it from `InvariantRootsLive`, `InvariantsReadThere` and `ReturnsReadThere`, given `OthersAndAtomic`, `RowTakesActs`, `JoinsAndHeaders` and `ReferencesSelect`; the reads of an entry are proved (`reads_at_entry`) | #2028, #2029, #2030: the parts; #2009 |
| `AcceptedOperationsDefined` | acceptance excludes every site that is undefined (open) | #2002 |
| `EntriesAndReturns` | an activation's first arrival is a run from its entry, and a return's, of a call that runs a body or of one made in place, a run from the call's continuation: `CallReturned`, with `writesAlike` and `shownAlike`, and the source of each referent the clauses read (`ReturnSelectionSource`); of a call made in place also `rowExecuted` and `rowAgrees` (open). It takes `StepStaysCovered` and `AcceptedCodeFormed` as well. #1912 proves it from `ReferencesSelect`, `CallWritesApart` and its four parts, below | #1992 to #1995: the parts |
| `JoinsAndHeaders` | the machine's record keeps the edge a join took, and a header is reached as its invariants' batches assume (open) | #1913 |
| `OthersAndAtomic` | other sources leave what a state reads as it was, and an atomic statement's state gets a root of its own (open) | #1914 |
| `ObjectStatesKept` | the state of an object no strand holds satisfies the invariants of its type (open). The induction of `piecesDescribe` carries it; it is no assumption | #1914 |
| `DescribePremises.accepts` | the program is accepted | none: a hypothesis of SAFE-1 to SAFE-3 |
| `DescribePremises.reads` | the reading is true of the program's records (`Reader.Reads`, `StateReading.lean`). Its rows run the operation table at the table's value rows (`table`). Its types are those the source writes, and the source is well typed by them where a value is passed on (`TypesRead`, `StateTypes.lean`). A type the source fixes and the reading does not give is refused, so a reading owes a type for every binding, literal and place of a program and knows every step a place selects by; a borrow's type refers to its place's. Of an operation row, a construction, a result list and an object's creation it asks that the value made be of the expression's type. A type name the setting does not read, of a struct for one, is tied by its uses alone. Its rows and its setting select the same places (`PlacesRead`, `StatePlaces.lean`): at each step of each place the source writes, the index of a field and of a payload field, the slot of a subscript with the path to it, the value of a measure and the cell a run is formed by; and so the tag and fields of a constructed, matched or destructured value, the fields of a result list, what a propagation passes on (`outcome`) and the bindings `release` and `remaining` name. The rows ask for a field, an arm's variant, a subscript cell and a measure by where the source writes it (`RowParams.step`, `.arm`, `.subscript`, `.measure`), and the reader answers by the type there. So a reader must keep the places of different files apart. The page selector is read apart from a field: a reading owes the type of each page's place and borrow (`exprTy`), with a proof that one map gives those types, each of the paged type's elements (`PageTypes`), and no answer of the rows at the selector. The rows have no form that reads a page count, so `p.pages.len` has its type by its form and stops outside the model. `operation` is tied by `table`, `callee` by the declarations, the types and these conditions, and `constant` is read by the rows and the symbolic code alike; no act of a state depends on `readOnlyTarget` or `resultRelease`, so nothing is asked of them here. Its effect rows (`rowWrites`, `rowPaths`), references to runs and call graph (`component`) are those the source writes. An entry's selection is the one its tokens write at the type it is taken from, a segment, a page or a window's part by the setting's cells (`rangeCells`), and `rowSlots` gives the slots those cells do (`RowRegion.Selects`). What the contract of a declared function outside the source promises holds of every result the rows return for it (`RowsRead`, `StateRows.lean`). An operation a call resolves to and a declaration names has no Domain failure (`total`), since such a call is judged by what the declaration requires alone | #762 for every source, with the setting #1880 fills; proved of the two whole programs (`StateReadingProof.lean`) |
| `DescribePremises.reads`, `constants` and `counts` | every named constant the setting reads is bound at the start to a value of its type, the integer it is folded to where it is folded to one, and its type is no reference's [CONST-2]; and each value of `u64` is a value of the type a length is read at [MSR-1]. A clause may read a constant of any type, so a condition on the folded integers alone leaves its reads without a value (`reads_at_entry`) | #762 for every source, with the setting #1880 fills; proved of the two whole programs (`StateReadingProof.lean`) |
| `DescribePremises.base` | the trusted base | none: a hypothesis of SAFE-1 to SAFE-3 |
| `DescribePremises.laws`, `.sound` | the first rows of the table above | #1880, #1205 |
| `DescribePremises.validity` | the setting's history counts a reference as valid exactly where chapter 7 does of the trace, and gives a range the capture of its last binding (`ReadsTrace`). The settings of the two whole programs, whose `refValid` is always true, do not meet it; `StateSetting.withOwnership` over the trace does (`Fixtures/ReferenceCounterexamples.lean`) | #762: the choice of `Reader.history`; #1880: the proof for a filled setting |
| `DescribePremises.ownership`, `.calls`, `.contexts`, `.rows` | the tables of chapters 7, 9 and 12 and of the other reasons | as in those tables |
| `DescribePremises.callsRead` | `CallReading` (`StateCallsAgree.lean`): chapter 9's boundary of each function is the one its declaration writes, its contract reads those of the written clauses and of the invariants its parameters take. Without it EFF-5 accepts a call whose places are not apart (`Fixtures/CallViews.lean`). It is computable (`callReading`) | #762 |
| `DescribePremises.compared` | `ComparedCallsApart`, of the executions that reach no parallel group: at each step that passes a call's arguments, the places EFF-5 compares are apart in the store, where their subscripts, ranges and shapes stand, a write covers no place above one it is compared with, and each row position has the by-value argument passed for it. `comparedApart_of_apart` gives the states' comparison from it | #508, from `ArgumentsDoNotInterfere`; #1967 places it in the induction, since that takes the states' answers at the machine of the step |
| `DescribePremises.lengths` | `LookupLengthsRead`, a limit: a function whose row or contract looks an element up through one reference parameter reads openly the length another parameter's row may write there. It leaves out a function with the row `reads(a[i]), writes(b.next), writes(b.len)`, whose calls EFF-5 accepts with one window for `a` and `b`. Only the proof of `CallWritesApart` uses it; `ReturnsKeepStore`, `InPlaceCallsDescribed` and the joins of `ReturnsGiveGuarantees` rest on it through that statement | #1997 removes it; #762 gives it for a program only if one is given before that |

`EntriesAndReturns` is proved from these (`entriesAndReturns`,
`DescribeProof/Entries.lean`); [LEAN-L8/1912.md](LEAN-L8/1912.md) says how
each part is to be proved.

| Statement | What it says | Owner |
| --- | --- | --- |
| `EntriesDescribed` | an activation's first arrival meets what its function's entry asks (`EntryArrival`): typed parameters, valid references, arguments apart (`comparedApart`), the requirements and the invariants. The start of the program takes them from the trusted base (open) | #1992 |
| `ReturnsKeepStore` | what a call that ran a body did to the caller's store: `CallReturned`, with `attributedWrite`, `writesAlike`, `shownAlike` and `PlaceApart`, and `ReturnSelectionSource`; and the machine in which the call ended (`CallEnds`), whose history the return has. It takes `CallWritesApart`, and through it rests on the limit `LookupLengthsRead` (open) | #1993 |
| `ReturnsGiveGuarantees` | the result, the postconditions and the invariants hold at a return, `ExitSources` among what its proof meets, and the acts that take the result write what they say (the part of `WriteGives` about a call); the same of a started call at its join, with what it did to the store, for which it takes `CallWritesApart` (open) | #1994 |
| `CallWritesApart` | each place a call's row writes is under one the caller declares (`attributedWrite`) and apart from what every other root reads (`PlaceApart`), before the call and after it; of a call of each kind. The three parts about a return take it, and its proof alone uses the limit `LookupLengthsRead`, which #1997 removes (open) | #1993 |
| `InPlaceCallsDescribed` | all of it for a call a row makes in place, `rowExecuted`, `rowAgrees` and `PlaceApart` included. It takes `CallWritesApart`, and through it rests on the limit `LookupLengthsRead` (open) | #1995 |
| `ReferencesSelect` | each reference the state reads through has one selected target, the place it holds; both `RowTakesActs` and `EntriesAndReturns` take it (open) | #2009 |

`DescribedKind` also takes `RaceFreeRuns`, which the composition of SAFE-3
derives (`ChapterTwelveRaceFree`).

**Two premises cannot be given one after the other.** No field of the four
chapters names `ordered` or `noMember`, but what gives a field may.

- `OwnershipPremises.holds` comes from `ProvesHoldsOfCover`, which takes
  `RunningCovered`. That comes from `CoveredRuns`, which `runsCovered` proves
  from `StatePremises.describes`, and `piecesDescribe` gives that from
  `DescribePremises`, whose field `ownership` contains `holds`.
- `holds` is stated where no execution has a race. `racesExcluded` proves that
  from `ContextPremises.faithful`, whose part `counted` `reached_of_realizes`
  gives from `holds`.

Each says of a whole execution what the other needs only of the machines
before it. So both have to be given together, machine by machine, by one
induction on the execution, and `ProvesHolds` needs a form that speaks of the
machines up to one. The composition is proved as it is stated; what is missing
is a way to give these premises for a program, which #1967 owes. Until then a
piece that uses `holds` should say at which machines, so that the induction can
give it there.

#1205 adds premises to the statements of part L8 that a sound derivation
needs. Each goes to the item whose statement or proof has what gives it.

| Premise of #1205 | What gives it | Owner |
| --- | --- | --- |
| `ReadSources`, both batches of a header and an invariant statement | `ClauseReadsAvailable` concludes it | #2029 |
| `ExitSources` | the callee's run to its end, where `ReturnsGiveGuarantees` derives the postconditions a return gives. No statement changes: its proof meets the premise | #1994 |
| `FrameSources`, at the frames of a run (`LocalDerivationSound`) | the reads of chapter 7's questions, and the lemma that proves `ReadSources` | #1880 |
| `WriteGives`, a part of `ActTaken` | `RowTakesActs` for a row's writes, those that evaluate a call's arguments among them, `ReturnsGiveGuarantees` and `InPlaceCallsDescribed` for the acts after a call | #1998, #2010, #1994, #1995 |
| `TransfersFormed` | `Accepts.complete`, whose part `unformedSteps` asks it at every point of the order, with the order. `acceptedCodeFormed` gives `CodeFormed`, and `accepted_states` that under `StateLaws` every point of the order has a well-formed state | #1910 gives both; #1967 states `TransfersFormed` from them, unless the statement is on main when #1910 merges |
| `MeasuresTyped` | the types of the values a covered state names, along the induction that proves `StepStaysCovered`, whose every point ends with the measures its relations read | #1967 |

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
| `separation` | `SeparationSound`: L9 for the derivation, L10 for a certificate's steps | #508 |
| `faithful`, `covered` | `CoveredIn`: `EffectCover` (L4, proved) for the writes, the map between the views, and the read half | #1882, from #508's read half |
| `faithful`, `sites` | `SitesFaithfulIn`: the rows of an overlapped run and their sites | #1882 |
| `faithful`, `stayLocal` | `RowsStayLocalIn`: no row names a place its frame may not name | #1882 |
| `faithful`, `counted` | `HandlesCountedIn` at each machine passed. `reached_of_realizes` (`OwnProofs/CountedRuns.lean`) proves it for every realized program, with the agreement of the machines its run reaches, from the rows' `RowsKeepHandles`, `ExitsWalkTheirType` and `StartsWalkTheirType` | proved; #1225: the three premises on rows |
| `faithful`, `firstFrame` | `FirstFrameTailsIn`: PAR-1 lets no member with a tail transfer overlap | #1882 |
| `faithful`, `names` | `CopiesUnnamedIn`: no step names a member's copy of a cell. The source's names come from the construct table [GRAM-13], and the names of the copies are reserved to the machine (`machineName`, `Realizes.lean`) | #1882 |
| `stops`, a member whose step waits | `MembersNeverWait` (L12, proved) excludes it, from `permitted`, `sites` and `stayLocal`; the composition uses it | none |
| `stops`, every other reason of chapter 12's | that contexts are joined, that statements begin on live objects, and that no row gives one of these texts of its own | #1882 |

### The other reasons a row gives: `RowPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `form` | L2's recognition and L13's names, for each row | #1879 |
| `typing` | L3's typing of each operand | #1879 |
| `modeled` | true once each form `StopOwner.unmodeled` lists has a row | the item `stopTable` names beside the reason, #1848 or #762; #1872 for a function's call in an atomic statement's guard, which stops with a reason listed under #1848 and is not part of that item |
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
| `ResultUntouched` | L2's graph and temporaries, L4's ownership and L12's joins, between an exit's write and the return sink | none: `ForwardedFailureReturned` takes it of the path it speaks of |
| `RunningCovered` | `CoveredRuns`, at each running frame's arrival | #1880 |
| `LocalDerivationSound` | `DerivesSound` (#1205), at the frames of the run, given that each read of a question of chapter 7 is available there and each reference it reads through points where the state records. The second follows along a run as it does for the clauses (`ClauseReadsAvailable`, #2001) | #1880, with `RunningCovered` and `QueryAgrees` |
| `QueryAgrees` | the translation of chapter 7's question keeps its truth | #1880 |
| `CellsAccumulate`, `CellsLawfulIn` | `siteCode_cellsAccumulate` and `siteCode_cellsLawfulIn` for every `SiteCode`, whose sites list no cells | none |

## What each item owns

| Item | Owns | Leaves to |
| --- | --- | --- |
| #1876 | `RealizesProgram` admits `.host`, `.input` and `.endExecution`, and the proved theorems of chapter 7 still follow | #1889: `.tail`; #1890: `.overlap`; #1896: host functions that create, share or end a handle; #1225: that the rows meet the relation. #1899: `.close`, `.create .frozen` and `.create .word` |
| #1877 | the condition that chapter 7's and chapter 9's views describe one program (`ViewsAgree`), with the map between their nodes, and the premises the tables say it proves from that condition | #762: the views themselves and that they agree; #508: the reads; #1891: calls that chapter 7's coarser row does not separate, functions of several results, and that the paths `apartGround` compares select places and miss each other's range bases; #814: that those places do not overlap; #1880: one valuation for both chapters, `RunningCovered` and `QueryAgrees`; #1225: the entry's node and `ParametersMissOpenedStates` |
| #1934 | `RowStopsExcluded`, open, which `OwnershipStepsProgress` follows from with the next row's. `rowStopsExcluded_of` gives it from four statements alone, of which the transfer's (#1937) and the guard's (#1938) are proved, without `FramesAgree`, so it does not wait for #814 | #1935, #1936: one statement each ([L4's table](LEAN-L4.md#the-rows-stops-in-four-parts-1934)); #1225: that the rows meet `attempts` and `headers` |
| #1895 | `ReleaseStopsExcluded`, proved | #1225: that the rows meet `attempts` and `headers` |
| #1879 | `StopsExcluded .form` and `.typing`, `ValuesWellTyped`, `TypeValuesExact` | #1043 and #1637: L3's own statements |
| #1880 | `holds`, from `RunningCovered`, `LocalDerivationSound` and `QueryAgrees`; a filled `StateSetting` and the laws the table above gives it, the reads of the setting from L6 (`rowPaths`, `rowWrites` and `component`, which `RowsRead` asks to be the source's; the slots a segment, a page or a window part of a row selects, `rowSlots`, which `RowsRead` asks to be those of `rangeCells`; the fields, slots and measures, which `PlacesRead` asks to be the ones the rows select; `Scope.requires`, `Member.accesses`, `Judges.next`), and one valuation that meets both chapter 7's and chapter 9's statements (`RunsAgree`) | #1205: the theory's laws; #893: what takes the setting as a parameter |
| #1881 | the statements of the five pieces and the proof that they give the order of the symbolic code's points, the description and the exclusion of `.operations` stops for executions that reach no parallel group (`piecesDescribe`); the judgments of the states acceptance reads; the conditions a true reading meets (`StateReading`) | #1910 to #1914: the pieces; #1915: groups run in order; #893: overlapped groups and `StepStaysCovered`; #762: the conditions of every source, and the reads of a type invariant |
| #1910 | `AcceptedCodeFormed`, proved with the order of `srcCode`'s points (`SymCode.Ordered`), and `accepted_states` | none |
| #1911 | `RowTakesActs` and `ClauseReadsAvailable` from their parts ([its record](LEAN-L8/1911.md)); the statement of `AcceptedOperationsDefined` | #1998, #2000, #2009, #2010, #2028 to #2030: the parts; #2002: `AcceptedOperationsDefined`; #1914: what they take of other sources |
| #1998 | `ExpressionsTakeActs`, which gives `RowsTake.calls`; that the row reaches a write inside a walk (`RowWrites`), for `WritesTake.takes` | #2009, #2010, #1914 |
| #1999 | the corrected statements on the validity of references ([its record](LEAN-L8/1999.md)): `ReadsTrace`, `historyAfter`, `historyLeft`, `Moment`, `ValidIn`, `CallEnded`, `InRow`, `RowWrites`, `RowReleases`, `KeepsComplete` and `FollowsAfter` | #762: the choice of `Reader.history`; #1880: `ReadsTrace` of the concrete settings; the parts below: the proofs |
| #2000 | `FormsTakeActs`; in its proof that a row comes to a walk (`RowPrefix`) in a store whose complete values the arrival has (`KeepsComplete`), and to a write of its own (`RowWrites`) or left the release of an owner that stays in scope (`RowReleases`), the condition of `InRow` on validity, the moment of an arrival (`Moment`, `ValidIn`), and `FollowsAfter` for each act but a write, a write through a reference and a declaration | #1998, #2009, #2010, #1914 |
| #2001 | the statement of `ClauseReadsAvailable`, the judgment of invariants' reads in chapter 7, the reads of an entry, and the proof that the three parts below give the rest ([its record](LEAN-L8/1911.md#what-the-clauses-read-2001)) | #2009: `ReferencesSelect`; #1913: `JoinsAndHeaders`; #762: `InvariantReadsListed`; #814: `RangesCounted`; #1995: that a call made in place has no reference parameter |
| #2028 | `InvariantRootsLive`: each binding an invariant reads is live and each reference it reads through valid, where it is read | #762: `InvariantReadsListed`; #1967: `holds` at the machines its record names; #1914 |
| #2029 | `InvariantsReadThere`: so what the invariants read is there, in the state each batch is derived in | #2028; #2009: `ReferencesSelect`; #1913: `JoinsAndHeaders` |
| #2030 | `ReturnsReadThere`: what a return's clauses read is there | #1967: `holds` over the callee's run; #1914; #1912: the comparison of the call's paths |
| #2009 | `ReferencesSelect` | #1914 |
| #2010 | `WritesTakeActs`: that a write, or a release the row leaves to its strand, is taken (`takes`), and `FollowsAfter` for a write, a write through a reference and a declaration (`follows`) | #2009, #1912, #1914 |
| #2002 | `AcceptedOperationsDefined` | none |
| #2023 | the state chapter's edges for calls of library functions and of host functions: the binding of their reference parameters and the record of events their returns are read in. Those edges do not exist yet. A row that applies an operation itself goes on from values only (`ownedAll_values`), so a call made in place has no reference parameter (`CallEnds.inPlace` asks it of the return's parameters, and #1995 proves it with `ArgumentsGiven`), and its return is read in the record of the calling row's own events. Where #1848 merges, a library function that takes a reference, `place_back(window: &w, ..)` for one, is entered as a function with a body is and binds its reference parameters to their entry names, and the typing chapter excludes the stop at an operation on a reference; a host function's call is a step of the host and can pass references | #1848: the rows of both calls; #762 above it |
| #1912 | the statements of `EntriesAndReturns`' four parts and the proof that they give it | #1911: the reading of places and the statements `CallsTake` and `ReferencesSelect` |
| #1992, #1993, #1994, #1995 | the four parts: `EntriesDescribed`, `ReturnsKeepStore`, `ReturnsGiveGuarantees`, `InPlaceCallsDescribed`; #1993 also `CallWritesApart`, which #1994 and #1995 take | #1998: the arguments of a call; #2009: `ReferencesSelect`; #1912; `CallWritesApart` also #1997, which removes the limit it rests on |
| #1997 | `PlaceApart` judged as WIN-2 does, in place of the limit `LookupLengthsRead` | #1911, #1912 |
| #1913 | `JoinsAndHeaders` | #1910, #1998, #2000, #2009, #2010, #1914: what it takes of them |
| #1914 | `OthersAndAtomic`, `ObjectStatesKept` | #1998, #2000, #2009, #2010: that a row takes its acts, for `ObjectStatesKept` |
| #1915 | `StatePremises.inOrder` | #893: `overlapped` |
| #1967 | one induction on an execution that gives together the premises that depend on each other: `holds`, the description of the execution and the count of handles; `MeasuresTyped` | #1880, #1910 to #1914: what each step gives |
| #1882 | `covered`, `sites`, `stayLocal`, `firstFrame` and `names` of `StepsFaithful`, and what `ContextPremises.stops` still says | #1798: `counted`; #827: live objects |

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
