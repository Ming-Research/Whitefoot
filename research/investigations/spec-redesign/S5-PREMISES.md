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

The premise that steps match their sites' views is divided too. #1882
corrects it, splits it and proves the parts the code alone gives; #1920 to
#1923 prove covered accesses, own places, declared waits, and joins,
statements and guards. Proving every part in one item was not taken: the
correction would reach main late, after the proofs of other items it waits
for, while others went on proving from the wrong premise.

The stuck reasons of chapter 7 are five statements: the machine's and the
unadmitted controls' are proved with their composition, and the rows, the
handles and the releases are an item each. Proving every group in one item was
not taken: the three groups could only be proved one after another, and the new
premises would reach main last, so that other work built on the old ones would
be redone.

## The premises

### Chapter 7: `OwnershipPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `realizes`, `accepted` | acceptance; the field takes it | none |
| `realizes`, `programFormed`, `namesFormed` | L2's construct table for the bodies the reader gives | #762 |
| `realizes`, `measuresKept` | no statement. L6's judgment of TYPE-2 gives only that no measure is written; the premise also refuses a reference formed at a measure, which TYPE-2 allows, and chapter 7's judgment does not judge TYPE-2 | #1897 |
| `realizes`, `programArgsApart`, `refArgsApart` | EFF-5's judgment (`eff5Check`); no statement carries it to chapter 7's view. Chapter 7's row keeps no subscript and no window part and also compares reference parameters no entry names, so some accepted calls do not meet them | #1877 up to that limit, #1891 beyond it |
| `realizes`, `tailArgsFromParams` | FN-10's judgment (`fn10Check`); the same statement is missing | #1877 |
| `realizes`, `rowsCover` | EFF-1's and EFF-2's judgments (`eff1Check`, `eff2Check`); the same | #1877 |
| `realizes`, `writesFromRows` | the substituted row EFF-2 and EFF-5 read (`eff2Check`); the same | #1877 |
| `realizes`, `callsTyped` | GRAM-8's argument count, L3's typing, L5's `judgeOp12`, L6's `returnCheck` and `fn10Check`; the same | #1877 |
| `realizes`, `nodeOf` of the entry | the map between the two views' nodes | #1877 |
| `realizes`, `entryTakesNothing` | the composition's entry takes nothing; an entry with parameters is #1824's | #1824 |
| `realizes`, a site and `stepRealizes` at each running frame | the construct table's rows. `controlMatches` admits none of the controls `.overlap`, `.tail`, `.host`, `.input`, `.endExecution`, `.close`, `.create .frozen` and `.create .word` (below) | #1876 for `.host`, `.input` and `.endExecution`, #1889 for `.tail`, #1890 for `.overlap`; no item yet for `.close`, `.create .frozen` and `.create .word`; #1225 for the rows |
| `realizes`, `joinsTakeUnboundStarts` | the rows of a join | #1225 |
| `realizes`, `apartGround`, that a covering pair of entries was compared | EFF-5's judgment at the caller | #1877 up to its limit, #1891 beyond it |
| `realizes`, `apartGround`, that the two paths' places do not overlap (`coveringPathsApart`) | `rowsApartHeld` of #814; #1877 takes this and the next row as one named premise, `CutEntriesApart` | #814 |
| `realizes`, `apartGround`, that both paths select a place and neither covers the other's range base (`coveringPathsApart`) | no statement | #1891 |
| `realizes`, `CreationsWalkTheirType`, `SharedStates`, `CapturesKept` | the rows of a creation, an atomic statement and a formation | #1225 |
| the objects atomic statements hold live (`StatementObjectsLiveTo` in `RunPremises`), which no field states | `reached_of_realizes` (proved), from `realizes`, `holds`, `constants`, `handles`, `walks` and `starts` | those fields |
| `realizes`, `LawfulCells` | L3's type property table; no statement of the model gives them | #1225 |
| `holds` | `ProvesHoldsOfCover` (L8, proved) from its three premises: `RunningCovered`, `LocalDerivationSound` and `QueryAgrees` (below) | #1877 |
| `constants` | L3's folded constants | #762 |
| `attempts` | `RowsAttemptTheirNode`: each access a row attempts, completed or stuck, is its node's next, and each selection whose operand is read took the variant its event names. `attempts_of_realized` gives it of the rows that complete without a claim; `stepRealizes` is true of a stuck row, so it does not follow from `realizes` there | #1225 |
| `headers` | `HeadersMatchTheirStatements`: an atomic statement's header is read-only as its handle is, and its guard's reads are the statement's; `controlMatches` compares neither | #1225 |
| `transfers`, `named`, `states`, `results`, `owners` | `transfersFollowTailCalls`, `programPlacesNamed`, `readOnlyStatesKept`, `resultsReceived` and `programReleasesOwners`, each decided on the bodies the reader gives; `states` also needs SHARE-2's judgment (`AtomicStmt.readOnlyWrites`) read on these bodies. `results` is false of a program whose expression statement drops a result of a type that is not primitive: the `expr_stmt` row of `Rows.lean` gives the call no destination, and has to give such a result a binding and its release first | #762; #1877 for `states`; #1225 for the `expr_stmt` row |
| `handles`, `walks`, `starts`, `edges` | `RowsKeepHandles`, `ExitsWalkTheirType`, `StartsWalkTheirType` and `EdgeInputs`: the rows | #1225 |

`OwnershipStepsProgress` (open) concludes from these that no strand is stuck
for a reason of chapter 7's. `ownershipStepsProgress_of_open` gives it from
`RowStopsExcluded` (#1934) and `ReleaseStopsExcluded` (#1895), which are open;
the reasons of handles (`HandleStopsExcluded`), the machine's own and those of
controls the relation does not admit are proved excluded.

### Chapter 9: `CallPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `realizes`, `NodeRealized` at each placed point | the construct table's rows | #1225 |
| `realizes`, `DestinationsRealized` | the same rows, with the nodes' paths read from one program | #1225, with #762's view |
| `structural` | `ControlCellsStructural`: the rows' continuations. `BodyView.numbered` is the structural graph's | #1225; `numbered` #1877 |
| `members` | `MembersRealized`: the rows' points inside a member and at its end. The witness reads both classes from a point of the source: `SourcePt.phase` is `memberReturnPhase` at a member's end, and a point where a member executes carries the caller its operands are read for (`SourcePt.caller`, set by `Site.entry`). The site alone does not tell: `SiteCode.siteAt` also gives it for the point that launches the run, which is no member's | #1225 for the rows, #762 for the classes |
| `values`, `exact` | L3's typing of values; no statement of L3 speaks of a machine's values | #1879 |
| `ReturnsLeaveNoReleaseWork`, `DestinationsExist` | the composition derives them from `OwnershipStepsProgress` | none of their own |
| `ChildrenJoinedBeforeLeave` | the composition derives it from chapter 12's `joins` | none of its own |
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
| `ordered` | `SymCode.Ordered`: no statement says the symbolic code of a source lists its points in an order. That each step is formed is a condition of acceptance (`unformedSteps`), and the two give `CodeFormed` (`codeFormed_of`) | #1881 |
| `describes` | `Describes`: no statement. It needs `ReadUse.available`, `ReturnSelectionSource`, `writesAlike`, `shownAlike` and `PlaceApart` at each step | #1881, for executions that take no overlap permission; #893 for the others, once the owner has chosen what SAFE-2 says of them |
| `stops` | the obligation of each applied row and subscript, derived in a covering state | #1881 |

`DescribedRunsCovered` (L8, proved) then covers every ready strand, given
`StepStaysCovered` (L8, open).

### Chapter 12: `ContextPremises`

The parts are stated in `ContextParts.lean` and `RowReasons.lean`, each of the
machines one step from a reached machine whose trace has no race. The view of
a site is the reader's for the point the site is launched at, which the
machine records (`Machine.launches`, `viewsAt`), and its places are read at a
launch of the site on a way to the machine at hand whose trace has no race
(`denotesAt`; `LaunchViews.launched_exists` gives one).

| Premise | What gives it | Owner |
| --- | --- | --- |
| `separation` | `LaunchesSeparate`, that is `SeparationSound` at such a machine: L9 for the derivation, L10 for a certificate's steps. The guard is no loss: places are read only from stores with no race before them, and all members of a site from one store | #508 |
| `covered` | `MemberAccessesCovered`: `EffectCover` (L4, proved) for the writes, the map between the views (#1877), the read half (#508), a part for the states of objects, which `EffectCover` leaves out, and the same up the call stack to the member's statement. The launch is one of any way to the machine, so the cover is to be proved of every way through it | #1920 |
| `places` | `RowsNameTheirPlaces`: no row names a place its frame may not name | #1921 |
| `waits` | `WaitsAreInTheView`: a member waits, and reaches a one-word cell of others, only where its view contains a waiting step | #1922 |
| `counted` | `HandlesAreCounted`: `HandlesCountedIn` at each machine passed. `reached_of_realizes` (`OwnProofs/CountedRuns.lean`) proves it for every realized program, with the agreement of the machines its run reaches, from the rows' `RowsKeepHandles`, `ExitsWalkTheirType` and `StartsWalkTheirType` | proved; #1225: the three premises on rows |
| `sites` | `SitesFormed`: each site is of two or more call statements of a function of the source. Proved of the sites `sitesOf` derives (`sitesFormed_of_sitesOf`) | #762, for the sites its reader gives |
| `views` | `ViewsHaveTheirMembers`: the view of a site's point has the site's members and accumulates no cell | #762 |
| `names` | `ReaderNames`: no name of the source, and no place the reader releases, is one the machine keeps for a member's copy of a cell | #762 |
| `joins` | `JoinsAreDefined`: contexts are joined before their activation leaves, and have a result for the binding that waits for one (WAIT-3) | #1923 |
| `statements` | `StatementsAreDefined`: an atomic statement begins outside every other, on a live object (`HeldObjectsLive`, #827; SHARE-2) | #1923 |
| `guards` | `GuardsAreDefined`: a guard only reads, and reads one-word cells only before the point (SHARE-3) | #1923 |

The composition derives the rest of `StepsFaithful`: that each launch has its
view's members and cells (`siteCode_launchesFit`, from `sites` and `views`),
that no member's first frame makes a self-tail transfer
(`firstFramesMakeNoTail`, proved: no row makes one yet, and the item that writes
that row gives it a premise), and that no step names a member's copy of a cell
(`siteCode_copiesUnnamed`, from `names`). `StepsFaithful.of_parts` puts them
together.

Two of the conditions on the reader have parts of their own:

| Condition on the reader | What it says | Owner |
| --- | --- | --- |
| `ReaderNames`, `source` | no name of the source is one the machine keeps for copies | #762 |
| `ReaderNames`, `release` and `remaining` | the releases the reader gives for such names are of such places | #762 |
| `RowPremises.texts` (`ReaderTexts`, below) | `operation`, `callee` and `outcome` of `RowParams` give only reasons `stopTable` lists, and none of chapter 12's, at every operand and path, reached or not. The model's operation table does (`Fixtures/ReaderConditions.lean`). The `callee` and `outcome` of the first and second cases do not: their texts are not listed, so #762's reader gives listed ones | #762 |

Each of the 25 reasons `stopTable` gives chapter 12 is excluded by one part.

| Reason | What excludes it |
| --- | --- |
| a member whose step waits (`whyMemberHost`) | proved (`siteCode_contextStops`): no row makes a host call or ends the execution yet. The item that writes such rows (#1848) excludes it by `MembersNeverWait` (L12, proved) instead, from the trusted base's choice, `waits` and `places` |
| "a strand with no activation" | `runningFrames`, proved of every code |
| "a member's copy holds no value", "a reduced cell that holds no value" | proved (`siteCode_contextStops`): the sites of a source's code list no cell |
| "a member entry without its site", "a site in no function of the source", "a member with no call of a function of the source", "a member that is no expression statement" | proved (`siteCode_contextStops`): a point the machine reaches inside a member is one its site's launch gave |
| "no statement at a member's position", "a member with no call", "a member that moves a part of a binding", "a member that is no call of a function of the source" | proved (`siteCode_contextStops`), from `sites` |
| `whyReturnUnjoined`, `whyTailUnjoined`, "a joined context of a binding statement left no result", "a join of a binding that no context this activation started writes", "a join point of no binding statement's starting call", "a join in a function that starts no whole statement" | `joins` |
| "an atomic statement inside another", "an atomic statement on an object every handle of which has ended", "an atomic statement on no object", "an atomic statement's handle place that holds no handle" | `statements` |
| "a guard's word read of a place that is no live one-word cell's word", "a guard's test reads a one-word cell at the point", "a guard that writes, consumes or claims" | `guards` |

### The other reasons a row gives: `RowPremises`

| Premise | What gives it | Owner |
| --- | --- | --- |
| `form` | L2's recognition and L13's names, for each row | #1879 |
| `typing` | L3's typing of each operand | #1879 |
| `modeled` | true once each form `StopOwner.unmodeled` lists has a row | the item `stopTable` names beside the reason, #1848 or #762; #1872 for a function's call in an atomic statement's guard, which stops with a reason listed under #1848 and is not part of that item |
| `texts` | `ReaderTexts`: the operation table, name resolution and forwarding outcome the reader supplies (`RowParams`) give only reasons that have an owner, and none of chapter 12's. Every other reason has an owner (`siteCode_stops`) | #762 |

A reason is a text (`.outside why`), and `StopsExcluded` compares texts. So
every `stops` premise, `form` and `typing` also says that no row outside the
owner's gives one of the owner's texts.

### Premises of the chapters' statements that no field names

`CallStepsProgress` takes only what the tables above give. The other
statements of L6 are not part of the composition, but L4's, L8's and L12's
owners read their conclusions, and they take these.

| Premise | What gives it | Owner |
| --- | --- | --- |
| `ResolvedOverlapSound` | `OverlapSound` (L4, proved), through the map between the views | #1877 |
| `RowCoverHyp`, the writes | `EffectCover` (L4, proved), through the same map | #1877 |
| `RowCoverHyp`, the reads | no statement | #508 |
| `CoversSelectCallPlaces` | false of some correct programs as it stands (`LEAN-L6.md`); it is restated with `RowApartSound` | #508 |
| `ConstArgsUnwritten` | CONST-2's judgment (`ConstProgram.writes`) | #1877 |
| `EntryReferentsApart` | the trusted base (`EntryMeets`, `Safety.lean`) | #1824 |
| `ParametersMissOpenedStates` | `ParameterStateApart` of L4, through the map | #1877 |
| `RowsFollowRenaming` | the rows use identities only as names | #762 |
| `SafeRuns` | the composition itself (`NeverStuckAt`, `RaceFreeAt`) | #516 |
| `LicensedCreatesNone`, `LicensedSharesNone`, `LicensedReadsNone`, `LicensedStartsNone` | conditions EFF-3 sets on a licensed call | none: hypotheses on the call, met where the statement is used |
| `ArgsUnchangedBetween`, `ResultsKeptBetween` | the state between the two calls of a deduplication (parts L4 and L8) | none: hypotheses on the two calls, met where the statement is used |
| `CallTakesNothing` | that the deduplicated call's step only reads, reads no one-word cell's word and ends no argument whose release does work (parts L3 and L4) | none: a hypothesis on the second call, met where the statement is used |
| `ResultUntouched` | L2's graph and temporaries, L4's ownership and L12's joins, between an exit's write and the return sink | none: `ForwardedFailureReturned` takes it of the path it speaks of |
| `RunningCovered` | `CoveredRuns`, at each running frame's arrival | #1877 |
| `LocalDerivationSound` | `DerivesSound`, at the frames of the run | #1205 |
| `QueryAgrees` | the translation of chapter 7's question keeps its truth | #1877 |
| `CellsAccumulate`, `CellsLawfulIn` | `siteCode_cellsAccumulate` and `siteCode_cellsLawfulIn` for every `SiteCode`, whose sites list no cells | none |

## What each item owns

| Item | Owns | Leaves to |
| --- | --- | --- |
| #1876 | `RealizesProgram` admits `.host`, `.input` and `.endExecution`, and the proved theorems of chapter 7 still follow | #1889: `.tail`; #1890: `.overlap`; #1896: host functions that create, share or end a handle; #1225: that the rows meet the relation. `.close`, `.create .frozen` and `.create .word` have no item yet |
| #1877 | the map between the nodes of chapter 7's and chapter 9's views, and every premise the tables give it: the two views read one program | #762: the views themselves; #508: the reads; #1891: calls that chapter 7's coarser row does not separate, and that the paths `apartGround` compares select places and miss each other's range bases; #814: that those places do not overlap |
| #1897 | `measuresKept`: chapter 7's proofs cover references to a measure such as a length | none |
| #1934 | `RowStopsExcluded`, open, which `OwnershipStepsProgress` follows from with the next row's. `rowStopsExcluded_of` gives it from four statements alone, of which the transfer's (#1937) and the guard's (#1938) are proved, without `FramesAgree`, so it does not wait for #814 | #1935, #1936: one statement each ([L4's table](LEAN-L4.md#the-rows-stops-in-four-parts-1934)); #1225: that the rows meet `attempts` and `headers` |
| #1895 | `ReleaseStopsExcluded`, which `OwnershipStepsProgress` follows from | #814: the statements of L4 it uses; #1225: that the rows meet `attempts` and `headers` |
| #1879 | `StopsExcluded .form` and `.typing`, `ValuesWellTyped`, `TypeValuesExact` | #1043 and #1637: L3's own statements |
| #1880 | a filled `StateSetting` and the laws the table above gives it, the reads of the setting from L6 (`rowPaths`, `rowWrites`, `component`, `Scope.requires`, `Member.accesses`, `Judges.next`) | #1205: the theory's laws; #893: what takes the setting as a parameter |
| #1881 | `Describes`, `SymCode.Ordered` and `StopsExcluded .operations`, for executions that take no overlap permission | #893: overlapped programs |
| #1920 | `MemberAccessesCovered` | #1877: the map between the views; #508: the reads |
| #1921 | `RowsNameTheirPlaces` | #1225: that the rows meet chapter 7's realization |
| #1922 | `WaitsAreInTheView` | #762: the views themselves |
| #1923 | `JoinsAreDefined`, `StatementsAreDefined` and `GuardsAreDefined` | #827: live objects |

No premise has two of these items as its owner. `SymCode.Ordered`,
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
| `.create .frozen` | a call of `frozen_new`, which the construct table's own row makes (`Prelude.objectOp`, `ObjectOp.apply`) | no item yet |
| `.create .word` | the supplied definition of `decision_cell_new` (`Prelude/Supplied.lean`) | no item yet |
| `.close` | the supplied definition of `shared_close` (`Prelude/Supplied.lean`) | no item yet |

#1888 covers the first three lines only; #814 and #1225 come after it. Until
the last three have an owner too, `realizes` stays unproved of the programs
that reach them once #1888 and #1225 are done.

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
