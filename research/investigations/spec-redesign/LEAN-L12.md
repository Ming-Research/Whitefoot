# Part L12 of the Lean model: concurrency and overlap permission

This record is no longer appended to and its tables are not updated: new
work writes `LEAN-L12/<item>.md` beside it. `proof/Whitefoot/theorems.txt`,
which it names, is removed; `proof/Whitefoot/open/` and `lake exe theorems`
say which statements are proved (#1802).

Item 500 (L12) models chapter 12 of `spec/next/kernel-spec.md` in the
library `Whitefoot` of `proof/`: the overlap permission (PAR-1 to PAR-4), the
order of host effects (HOST-1), starting calls (WAIT-3) and shared objects
(SHARE-1 to SHARE-3). This note records what the part changed in the machine
of part L1 and why, the parameters through which its judgments wait for the
parts not built yet, the readings it takes of two passages, and how large it
came out. It is a design record and a measurement on the day it names; it is
deleted with `spec/next/` at the switch (C13).

## The machine changes

Chapter 12 says what the machine does at an overlap site, at a guard and at
a join; part L1's machine did each of these in a narrower form.

- **One code, the overlap a choice.** L1 wrote whether a site overlaps into
  the code: an overlapped member's rows read and wrote its accumulation
  copies by name, so executing the members in order was another code. The
  owner chose one code (item 500, question `overlap-in-machine`, option 1):
  `Control.overlap` marks a site, and `Env.overlap` is the implementation's
  choice at each site, by the origin that reaches it and that origin's count
  of sites; the default takes no site. Not taken, the members execute in
  order as frames on the current strand (`inOrderMembers`). Taken, they start
  as strands (`startMembers`), and every access of a member under a cell it
  accumulates goes to its copy (`Place.redirectBy`), a binding of the
  member's activation that starts at the row's identity, or holding nothing
  for a mark, as WAIT-2 line 4 says; the join combines the copies
  (`reduceCell`). A listed cell is one place, or stands for the elements of an
  array, of which a member has one sparse copy and the join combines those that
  some member contributed to ([LEAN-L12/2139.md](LEAN-L12/2139.md)).
- **A member reaches what its starter reaches.** Executed in order, a
  member's frames run on the starter's strand and reach what it reaches; a
  taken member starts with the same reach (`startMembers`): its own site's
  copies first, then its starter's, so a cell of an enclosing site that this
  site does not accumulate reaches the starter's copy; and the objects the
  starter's atomic statement holds, which the member reaches without holding
  them (`Strand.within`), being part of that statement's block. The join
  combines a site's copies into the cell as the joining strand reaches it,
  so a nested site's join, executed by a taken outer member, combines into
  that member's copy (`reduceCell`). Every place a control names and every
  write it makes go through the same reach (`Strand.reached`,
  `Strand.writes`), so a read-only statement's block writes its state through
  no step, a lifecycle write included.
- **Origins.** Each frame carries an origin: a context's is its strand id, a
  member's is its own id whether or not its site is taken. Activation and
  object identities, input values, host outcomes, the strands an origin
  starts and the sites it reaches are counted per origin (`Machine.origins`),
  and the inputs' orders name origins (`inTurn`). Both choices of one
  execution then name the same members, objects and inputs, nested sites
  included (PAR-2 line 4), which is what lets a statement compare them under
  one environment. For a context the origin is its strand, so every L1
  fixture keeps its outcome. Each event records its origin, and the machine
  records each member's site, place and whether the site was taken
  (`Machine.members`), which the statements read.
- **Atomic statements.** The machine's statement holds its target and each
  object it names beside it once ([LEAN-L12/1980.md](LEAN-L12/1980.md)). A
  statement that names cancellation states beside its object [SHARE-2] is
  judged by `atomicStatement` and has a row, unless it names a state that
  settles once through a handle that may write; chapter 7's relation does not
  admit it yet (#2125). Its header (`Atomic`) gives whether the target's handle
  is read-only, the objects beside the target, the one-word cells its guard
  reads (none in a source's statement [SHARE-2]) and the guard's test. Each
  word read is a step of its own and a shared effect before the point; the
  point is a step at which no other strand holds any of these objects and the
  test, on their states then and on the values read, is true (`atomicStep`). A
  test that is false reads the words again when one of them was claimed since,
  and otherwise waits, so the strand stops until another strand's write or
  claim changes what the test reads (SHARE-3 lines 4 to 6). A statement may
  write the state of its target alone, and not where the target's handle is
  read-only (`StrandReach.writeHolding`); and a row's release of a place is
  now admitted as a consumption is, so neither a read-only statement nor
  any row releases a part of a state it may not write or of a frozen value.
- **Starts and joins.** A start may give the binding of a binding statement
  (`Control.start`'s `dest`); `Control.joinOne` joins the one strand whose
  result goes to that binding and writes it (`joinResults`). `Control.join`
  still joins every strand an activation started, at its exit.
- **A host call that does not wait.** It is one step and one host effect,
  one event (`EvKind.hostNow`) carrying its step's accesses, its outcome from
  the inputs by origin, and a member may make one; a waiting call stays stuck
  in a member (WAIT-2 line 6). This part wrote it as a control of its own,
  `Control.hostNow`; part L6, which merged after it, made it
  `Control.host` with `waits` false, the one host call control, which names
  the function, its arguments and the places the host writes.
- **A close's place.** A close gives the state to a place whose root admits
  that write as it admits a row's (EXEC-2), judged at the close; L1's close
  wrote the place at the end of life unchecked, so a close could change a
  frozen value or a read-only statement's state (`closeIntoFrozen`,
  `closeInReadOnly`).

### The interface the other parts meet

Items 492 (L4), 494 (L6) and 503 (L1's proofs) work on the same machine.
Whichever merges second aligns at these places: `Event` has a third field,
`origin`, filled in one place (`Machine.emit`); `Frame` has `origin`; the
counters moved from `Strand` to `Machine.origins`; `Control.start`,
`Control.atomicBegin` and `Mode.atomic` changed their arguments, and
`Control.joinOne` and `Control.hostNow` are new (part L6, merging second,
folded `Control.hostNow` into its `Control.host`); `execRow` takes a
`StrandReach` instead of a list of held objects. Item 492's three changes (a release's
type walk, a range reference form, two scope events) touch none of these
fields; its new events go through `emit` like every other.

Item 503's determinism argument (`Determinism.lean`, `StepShape.lean`,
`Fixtures/Determinism.lean`) merged first, and this part met it there:
- `Machine.Same` also compares each origin's counts and the members recorded,
  whatever the order of their lists.
- `ReachableWellFormed` reads the counts of an origin where it read a
  strand's: each strand but the root is `o ++ [k]` for a `k` below the
  origin's starts, each object and activation is below its origin's
  creations and activations, and no two entries of the counts name one
  origin. An in-order member's origin is no strand.
- `stepStrand_open` covers a begun statement's step (`atomicStep_open`).
- The scripts' state comparison and the orders they take from a trace use the
  branch's frames, modes, strands and origins. `reduction` is checked under
  both choices at its site; only the taken one has two strands, so its pairs
  of commuting steps are counted there.

The rule it brought, that a binding exists only while its activation does
(EXEC-2), needed no change here: every activation, a member's included,
begins through `bindArgs`, an in-order member's ends at its return, and a
taken member's at the join after its copies are read.

## The judgments and their parameters

`Permission.lean` and `Sharing.lean` decide the static sentences, each a
function that gives a permission or no rejection, or a rejection with its
rule, location and payload. They read a view of the program whose facts
other parts give once they exist:

| Parameter | What it gives | Part | Premise the statements take |
| --- | --- | --- | --- |
| `Member.accesses` | a member's footprint from its construct rows, operand evaluations and substituted call effects ([#2086](S5-PREMISES/2086.md) supplies the call contribution, #2266 assembles it once) | L2, L6 | `AccessCovered` checks ownership on the concrete root. Outside a member's own storage, only a non-private view access can cover a root that belongs to no sibling, even for an unresolved path. A write needs a write, and a place that covers it. A read may lie instead at a word that says where a listed place is, as a ring's `head` (`FootAccess.Covers`). |
| `Judges.separate`, `Judges.separateWith` | the one derivation's verdict, without or with the relations of a certificate's steps, on two places not overlapping whenever both accesses are made: from the facts of the state before the first member and those each of the two members itself establishes up to its access, its branches' conditions included, and none of a member before it (PAR-1, PAR-2) | L9, deciding L4's relation | `SeparationSound`: a proved obligation holds of the places its places stand for, at two distinct members of a site, which are the places each member reaches when run alone from the launch (`Denotes`). Proved with steps' relations, it is taken only for a lower and a higher iteration in that order (PAR-3), only at a certified loop's site (`V o n = .certified l`) and for the relations `judgeProofSteps (J.steps l) b l.steps` gives, which a derivation sound with premises that hold meets (LEAN-L10.md, the L12 hand-off). `PositionReadsApart`: what one member lists to write overlaps no word another member's separated place is found through, and no place overlaps its own |
| `Judges.obligations` | the one derivation's verdict on each member's obligations without facts established by earlier members or other iterations (PAR-1, PAR-2) | L9 | `MemberSite.unbarred` derives passage of the check in `Member.barred` for every launched index. `ObligationsSound` below gives the isolated execution consequence. |
| `Judges.steps` | for each certified loop, the judgment of its certificate's steps at the names live at that loop and its state after its endpoints are evaluated: their formation, PRF-2's lookups, their derivation and fold (L10's `StepJudge.at` that place and state) | L10, at L8's state | none: `Judges.certificate` passes the steps to L10's `rejectCertificate`, which gives PRF-1's and PRF-2's rejections, and the steps' relations to `separateWith` |
| `Judges.basis` | whether the basis of a separation obligation decides it, the theory step alone (DER-3), with the facts `separate` has and no step's relation | L9 | none: only a certificate's redundancy [PRF-1], which L10's `rejectCertificate` judges, reads it |
| `Judges.identity` | whether a row has an accumulation identity at a cell's type | L3 (OP-17) | `CellsLawfulIn`: at each site the execution at hand passes, such a row is associative and commutative with its identity on both sides at the cell's type, which holds the identity and is closed under the row (`AccRow.Lawful`), and the cell holds a value of that type |
| `Judges.body`, `Judges.callees` | what a callee's body does with a reference parameter's referent | L2 | read only for a loop's permission, PAR-4 line 8 |
| `Judges.next`, `Judges.oneWord`, `Judges.nodes` | the [declared boundary graph](S5-PREMISES/2086.md) and one-word cells from #2086, connected by #2266 | L6, L3 | none: the closure visits each node once |
| `TypeTable` | each type's linearity, placement, shared-access and changes-by-itself cells, and its owned parts | L3, L4 (OWN-15) | `TypeTable.Closed`: the owned parts of the state a handle part names are owned parts of the type that owns the handle; `StatesTyped`: each object's state has a type whose owned parts include a handle to the type of every state its value holds a handle of. The cases state the cells their documentation gives |
| `StartingCall`, `AtomicStmt` | where a starting call stands, what its callee is; what a statement's guard and block reach | L2, L6 | `StartArgsAreValues` for the machine's starts |
| `Views` | the view of each overlap site, by the origin that reaches it and its count | L2 | `PermittedChoice` admits only permitted sites. `SitesFaithfulIn` matches the statement list by index and length, with a partner for each taken statement. Iterations share one view. The listed cells agree with the view's cells, places and family kinds, and a waiting step has a view that may wait. |
| the code of each listed cell | what a member does with a cell its site lists | L2, from the construct table's dataflow columns (PAR-4) | `CellsAccumulate`: in order, a member run alone from before its first event until it returns, once with the cell holding one value and once another, each a value its copy may start from, makes the same events, leaves every other place the same, and leaves the cell as its family says: an operation's row applied to each start and one contribution, or a mark's value in both, or each start unchanged. Of a cell that stands for elements it varies one element at a time |

`CellsAccumulate` is the machine's form of PAR-4 lines 3 and 6: a write of
the cell is the row applied to the value read and to a value that reads no
cell, and a read reaches only those writes. Without it a view can call a
write that ignores the cell an accumulation, and the copies combined at the
join give another value than the members executed in order (`putInto` with
`overwrite`). It compares two executions of one member that differ only in
the cell's starting value, so one of them may start at the identity, or at
no value for a mark, as a taken member's copy does.

### The premises and the parts that give them

A premise another part gives is a fact of the steps the execution at hand
already took, of its trace or of a machine it passed and the step it took
there. Part L4's statements taking `RunPremises` require the trace so far to
have no race. Its independent handle count uses reachable frame agreement
without that premise. Part L14 composes the two parts by induction on the execution
(`LEAN-L12-PROOF.md`, section 3). Item 514 corrected the premises to that
form; "on main" names the statement of the giving part that gives it, where
one exists.

| Premise | Of | Part that gives it | On main |
| --- | --- | --- | --- |
| `CoveredIn` (`AccessCovered`, `OwnRoot`) | each program access of a taken member in the trace, including consumption of a binding that holds a handle | L4 and L6 give the effect cover from L2's footprints (PAR-1). L1 identifies the separate release of the object itself (EXEC-2, EXEC-6, STOR-8). | `Machine.objectReleaseAt` checks the trace index and object record. EXEC-4 still compares that event. |
| `SitesFaithfulIn` (`wordCallsIn`, `Machine.privateWord`) | each launch and waiting step. At each prefix and for each enclosing member, the declared boundary reaches a one-word cell or the cell and every object through which it can be reached remain private to that member. | L2 supplies views (GRAM-13), L6 declared boundaries and L3 the type classification (PAR-1, PAR-2, TYPE-12). L1 gives the creating origin and begun statements (EXEC-2). L4 supplies the locations of retained handles, including those in object states (OWN-1, SHARE-1, SHARE-2, WAIT-3). | `Machine.handlesConfined` checks the set of enclosing objects. `SitesFaithfulIn.wordPrivate` applies `MemberSite.unbarred` to word reads and claims. |
| `RowsStayLocalIn` (`RowSources`, `LocalTo`) | each executed row names places selected before that row. A word starts without handles. A claim leaves it unchanged or installs a value without handles or references. Inputs and both kinds of host result deliver values. | L4 supplies `rootSel` and location and reference facts (REF-1, REF-3, WAIT-3). L1 supplies values (EXEC-7, HOST-2). L2 and L3 supply the creation and claim rows for the opaque verdict (SHARE-3 and the appendix's DecisionCell operations). | a waiting host outcome is checked on delivery |
| `Control.handleSelected` in `RowSources` | a share or the beginning of an atomic statement reads a handle for its target. The atomic target must be a live shared object with a positive count before the statement begins. | L2 gives the operand reads (GRAM-13, SHARE-2), L4 their selections (REF-1, SHARE-1) and L1 the target identity and count (EXEC-2). | applies to actual rows in every context and to isolated shares in `SoloRow` |
| `HandleSources` (`SelectsHandle`, `ReadIn`), `Machine.guardWordSource` | a frozen read, word read or claim follows concrete reads of its handle sources, including intermediate frozen fields. The header selects each guard word. At every actual read or retry the frame still selects a handle for that word and the object has the right kind, is live and has positive count. | L2 and L4 supply the selections and handle validity (GRAM-13, REF-1, SHARE-1, SHARE-2, SHARE-3). L1 supplies the object record (EXEC-2). | applies in every context, including rows outside members, guard tests and isolated rows. The concurrent realization still owes these facts. |
| `HandlesCountedIn` (`handlesHeld`) | every machine the execution at hand passed | L4 (EXEC-2's count of handles) | `countHandles` proves `Realized.CountHandles` for every realized program under [block H's premises](LEAN-L4.md#block-hs-parts) |
| `CellsLawfulIn` (`AccRow.Lawful` at a type, `Family.Holds`) | each site the execution at hand passes | L3 (OP-17) and L5 (the rows' values) | none |
| `StepsFaithful` | the execution at hand | the four above but `CellsLawfulIn`, with `PositionReadsApart` and `FirstFrameTailsIn` (a tail transfer of a member's first frame only where its view may leave; L2 and L6, PAR-1) and `CopiesUnnamedIn` (`CopyNamesApart`, below, at every step taken) | none |
| `OrdersCover` | the machine at hand | EXEC-7: the inputs of an execution are exactly its orders; part L1's `InputsDetermineContexts` takes it too | an input, given by nothing |
| `ChoiceFaithful` (`MemberFacts` at every machine of every execution under an `Env.Within` environment, and no strand stuck at any of them) | every execution that takes no more sites than the choice at hand, whatever its orders, with the views of each machine reached; only the statements that compare results take it | part L14, once its induction has excluded races for every permitted choice (`LEAN-L12-PROOF.md`, section 3). That no strand is stuck is the conclusion of the safety theorem (`safeRunsUnderEnv`), no assumption about the source program | none; the first overlap case has it (`overlapCaseChoiceFaithful`) |
| `HandlesFaithful` (`HandleFacts`: `MembersEndNoOutsideShared`, `FrozenHoldsNoShared`, `owed`) | the same executions; the three simulation statements take it, and pieces 2 and 3 | `handlesFaithfulFollows` (#1933) proves the three from `HandleViewsFaithful` (`ChoiceFaithful` with views that tell the handles of shared objects, PAR-1), `HandlesNotMade` (EXEC-2, EXEC-7, HOST-3) and `CreationsListHandles` (STOR-3, SHARE-1, TYPE-12). [`S5-PREMISES.md`](S5-PREMISES.md#the-handles-of-an-overlapped-run) names what gives those | the three new premises are open; the first overlap case has it (`overlapCaseHandlesFaithful`) |
| `¬ Race m.trace` (`TakenFaithful.raceFree`), for pieces 2 and 3 of the simulation | the trace of the execution at hand | this part, `ChapterTwelveRaceFree` | open |
| a word's claims as when read, in `GuardChangesOnlyByWrites` | the machine at hand | the model's step rule: a guard reads a word again after a later claim; a source's guard reads none (SHARE-2) | a premise of the statement; its companion, that the step writes no part of such a cell, names the cell since a claim is counted for the whole of it |
| the object lives after the step, in `ReadOnlyNeverWrites` | the step at hand | EXEC-2, a statement counts as a handle until it completes | a premise of the statement |
| `CellsAccumulate` | the code | L2, the construct table's dataflow (PAR-4) | none; it cannot be of the execution at hand: it compares two runs of one member from different starting values of the cell, which no one execution takes |
| `StartArgsAreValues` | the code | L2 and L6, the starting calls (WAIT-3) | none; unchanged |
| `ObligationsSound` | every solo prefix from an actual `MemberStart`, including the next operation and the program accesses in every successful extension | L9 and L4 give the independent obligations of PAR-1 and PAR-2. L1 supplies per-origin outcomes and inputs with orders open (EXEC-7). L2 and L6 give the enclosing footprints (GRAM-13, EFF-5). | a failed step has no event. Object release uses the same distinction as `CoveredIn`. |
| `SoloRow`, `SelectsHandle` | the isolated frame selects locations before executing the row. A share, frozen read or private word access requires concrete reads of its handle sources. | L2, L4 and L6 from GRAM-13, REF-1, REF-3, SHARE-1, SHARE-2, SHARE-3, EXEC-2 and PAR-1's nonwaiting and one-word restrictions | the current L4 realization alone does not supply this for concurrent code |
| `MemberSite.Targets` | the post-row store and starter's reach at each taken launch, including the prospective reduction accesses and coverage in all enclosing taken views | L2 and L6 give cell identity, separate cells and footprints (GRAM-13, PAR-1, PAR-4). L3 gives types and `CellsLawfulIn`. L4 gives selection and existence (REF-1, EXEC-2, EXEC-5). L12 uses the starter's holdings (WAIT-2, SHARE-3). | no join event required. Of a cell that stands for elements it speaks of those some member accumulates into (`MemberSite.Uses`) |
| `CopyNamesApart` | program operands, reference targets and parameters avoid the machine's copy names before redirection on executed rows (`CopiesUnnamedIn`) and isolated paths, including varied starts | L2 gives the source names (GRAM-13), L4 reserves machine names (`machineName` in `Realizes.lean`), L1 redirects cell accesses under WAIT-2 | applies to successful rows only |
| `MemberSite.Contributions` | Compare two legal copy starts, including the actual launch at identity or absence. Each access to a copy must reach the same destination when its suffix is restored on the starter. | L2 dataflow under PAR-4, L3 types and OP-17, L4 operand locations and L1 redirection under WAIT-2 | `CellPart.copyAccess` checks the accessed path. `CellsAccumulate` remains the premise for whole executions. |
| `MemberResources` | stored handles and the type walk or end of life currently pending on a member | L2, L3 and L4 from EXEC-2, EXEC-6, STOR-3 and LIV-1, with L1's object records and L12's exclusion of waiting closes | the count at each prefix comes from `StepsFaithful.counted` |
| `MemberFacts.soloHandles` (`StoredHandlesLive`, `HandlesCountedIn`) | every machine of a member's run alone from an actual `MemberStart`, through its cleanup and its return | L4 (EXEC-2: no step installs a handle of a dead object, and each live object's count is the handles held), as for the actual execution | an isolated run from a reinstalled copy owes neither; the live count alone misses a handle written after its object died (section 4 of `LEAN-L12-PROOF.md`) |

`MemberFacts` collects these premises with the existing separation,
permission, value-argument, resource, reachability and trace premises.
The source parts still owe their discharge in L14. Section 4 of
`LEAN-L12-PROOF.md` gives the counterexamples and the transfer argument.

## The statements

`proof/Whitefoot/theorems.txt` lists the L12 statements from
`Concurrency.lean` and the lemmas the proof blocks exchange in
`ConcurrencyLemmas.lean`. The proofs of `AccumulationRecombines`,
`AccumulationAnyTree` and `MarkRecombines` are in `Concurrency.lean`.
`proof/Whitefoot/ConcurrencyProof/Judgments.lean` proves
`CertificateGivesDisjointness` and `NoLinearSelfHandle` without reading
a step (item 823).
`LEAN-L12-PROOF.md`, section 7, names the block that proves each of the
rest, and `theorems.txt` groups the rows by block.

`MembersNeverWait` says that no overlapped member comes to a step that waits
(`Control.waits`), where the choice overlaps only what is permitted, the
sites passed are faithful and each step named only its frame's places
(`ConcurrencyProof/MembersNeverWait.lean`). Part L14 takes it
(`noMemberWaits`) to exclude the stop `whyMemberHost`, which a member at a
waiting host call or at an end of the execution would give.

The five place statements are premises of `memberPlacesStable_of` in
`ConcurrencyProof/MemberPlaces.lean`. The proof of `MemberPlaceFrame` in
`ConcurrencyProof/MemberPlaceFrame.lean` shows that a step from a reachable
state preserves the existence and subtree contents of every place outside
its write footprint, from the observation at each path that no write
covers. `ConcurrencyProof/MemberLineage.lean`
proves `MemberLineage` directly from the actual execution and
`MemberFacts` (#1119). `ConcurrencyProof/MemberPlaceSources.lean` proves
`MemberPlaceSources` from the member facts, history, position and
agreement on the current bindings (#1120).
`ConcurrencyProof/MemberOrdinaryPlaces.lean` proves `MemberOrdinaryPlaces`
for the ordinary needs of a member and the reduction targets of a waiting
starter, including cells with no contribution (#1121). The proof of
`MemberObjectPlaces` in
`ConcurrencyProof/MemberObjectPlaces.lean` follows the handle reads through
frozen objects and rules out outside claims on a private word; the same
file proves `FrozenRootKept`, that a frozen root keeps its value along any
path from a machine at which its object exists while the object lives, and
`FrozenNeverChanges` as its instance (#1130). `memberPlacesStable` applies
`memberPlacesStable_of` to the five proved premises and fills the
`MemberPlacesStable` row (#1525).

For a nested overlap, `ConcurrencyProof/MemberJoin.lean` derives
`MemberJoinTransfers` from five statements. `ConcurrencyProof/JoinAvailable.lean`
proves `MemberJoinAvailable` (#1128). The targets keep their shape, contents
and access rights, and the copies agree with the children's isolated returns.
A child's first activation may already be gone after a tail transfer, as
`tailMembers` in `Fixtures/MemberSteps.lean` shows.
`ConcurrencyProof/JoinReduce.lean` proves `MemberJoinReduce` from the available
targets and copies, including removal of the remaining child activations
and resumption of the starter. Each paused start
retains its own interval of protection. `JoinSegments.chain` connects
the replayed values at child boundaries to the actual column of copies.
`memberJoinFirstStep_of` also needs the place and ordinary step statements
and `MemberFacts` at the committed successor. One of the five, the replay
of one child on its starter's stack, `ConcurrencyProof/JoinReplay.lean`
derives from five statements of its own (#1166 to #1170) and
`FrozenRootKept`. These implications leave
the join itself open in the table.
`ConcurrencyProof/JoinOrder.lean` derives the ordered replay,
`MemberJoinOrder`, from six statements in `ConcurrencyLemmas.lean`
(`memberJoinOrder_of`, #1131): the launch correspondence, the effect of a
step on a place's observations, the ordinary and the object inputs of
each child, the completed prefix of segments, and the ordinary protected
places. `ConcurrencyProof/JoinStart.lean` proves `MemberJoinStart` (#1159),
including the initial targets and the counts through readiness, and
`ConcurrencyProof/JoinPaths.lean` proves `MemberJoinPaths` (#1160).
`ConcurrencyProof/JoinSegments.lean` proves `MemberJoinSegments` (#1163):
each child replays from the cut's target values as its varied copy starts,
and each target exists at the next cut because the child's first
activation outlives its return. `ConcurrencyProof/JoinStorage.lean` proves
`MemberJoinStorage` (#1164), the ordinary protected places and whole
records after the last child, from `MemberChildSources` (#1595, #1644), and
the machine now ends an activation a tail transfer began at its strand's
last return.
`ConcurrencyProof/JoinObjects.lean` derives the object inputs and the
objects after the last child, `MemberJoinObjects`, from six statements
(`memberJoinObjects_of`, #1162): the lifetime facts of objects
`ObjectRootSteps`, `AbsentRootsEmpty` and `JoinChildrenFresh` (#1599), the
inputs at a cut `JoinObjectInputsHold` (#1600), the frozen values
`JoinFrozenAgree` (#1601) and the words after the last child
`JoinWordsAgree` (#1602 corrects the comparison, #1639 proves it); a word is
compared by lifetime as a frozen value is. For that comparison
`JoinReplayed` now hands on the replay's own relation for the frozen values
and words the replay compares, not only for those the starter selects, and
the words the child's subtree did not create that the replay has not recorded
dead as they were at the cut. `ConcurrencyProof/ObjectRoots.lean` proves the
three lifetime facts (#1599) from the one-step law of `MemberObjectPlaces.lean`
and the reserved origins of `FrameStep.Inv`, and `ConcurrencyProof/JoinFrozen.lean`
proves the frozen values after the last child (`joinFrozenAgree`, #1601) from
them and the event facts of `ObjectEvents.lean` (#1640), and
`ConcurrencyProof/JoinWords.lean` the words after it (`joinWordsAgree`, #1639),
from them, the one-step law's new word field and the unbarred members' private
cells. The other two
statements of the ordered replay (`MemberJoinInputs`, `MemberJoinObjects`)
and `MemberJoinOrder` stay open in the table, though the six statements
`memberJoinObjects_of` reads are proved.
`Fixtures/JoinHandlePositions.lean` proves the premises of the join at
the inner join of `JoinHandle` in `MemberOrigins.lean` and refutes the
storage comparison `MemberPosition` made before #1131 (`old_fails`).

`ConcurrencyProof/JoinLaunch.lean` gives the launch implication
`memberJoinLaunch_of` from `MemberFactsRestrict` and `MemberPlacesStable`.
The isolated step supplies the accesses to protect before comparing
the rows. This covers entries and arguments selected by reads, even
after earlier writes in the row. Each entry's index identifies both
its strand and its in-order frame. With no entries the continuation
is on top immediately. `memberJoinLaunch` in `JoinStart.lean` applies it
to the proved `memberFactsRestrict` and `memberPlacesStable`, so
`MemberJoinLaunch` is proved without premises and its row is proved.
`Fixtures/MemberSteps.lean` only passes the implication's result to
`memberJoinTransfers_of`.
The solo execution (`Env.solo`) no longer stops at the host's
termination, whose count includes host effects of absent strands.
Otherwise a defined isolated host call could be untaken, and
protection would name none of its places.

`ConcurrencyProof/MemberPrefixes.lean` derives `MemberPrefixesMatch`
from `MemberPrefixPositions`. `ConcurrencyProof/MemberRestrict.lean`
proves `MemberFactsRestrict`, the induction's premise that the same
source facts hold at earlier machines. `ConcurrencyProof/MemberBirths.lean`
proves `MemberBirths`, which supplies fresh identities and initial
comparisons for new taken members. `ConcurrencyProof/MemberOtherSteps.lean`
proves `MemberOtherSteps`, which preserves existing comparisons across
every step other than the member's own strand step, including host
production. `ConcurrencyProof/MemberPrefixInduction.lean` proves the
[induction](LEAN-L12-PROOF.md#five-parts-of-the-prefix-proof);
`MemberPrefixPositions`, `MemberPrefixesMatch` and `TakenMemberStepsDefined`
stay open only because they still need the open `MemberJoinTransfers`.

The statement that taking a permission changes no observable,
`PermissionKeepsInOrder`, has two directions. Each final execution that
overlaps nothing and in which every member returned is matched, under the
same environment, by one of the permitted choice with the same store, end and
history. A member that does not return in order may be followed by later
members when the site is taken, which write their own parts (`stuckMember`):
PAR-1 promises the in-order values at the end of the members, and
`NonCompletingIteration` states the other case, as it does for an execution
another strand ended before a taken site's join (`cutBeforeJoin`). Each final execution
of the permitted choice that the host did not terminate, that is past the
join of every taken site and that leaves no strand owing a step
(`Machine.Settled`) is matched by one that overlaps nothing under a member-reordering of its environment
(`MemberReordering`): the same host outcomes, input values, trusted base and
release order, its orders differing only in the relative places of origins of
different members of one taken site, except the order in which a frozen or
word object's handles end, which is free (`nestedRelease`): another member may
end the last one and so clean the object up. That environment is needed because the
order of two members' host effects is itself an input, and the execution
that overlaps nothing can follow only member order; the fixture `twoHosts`
shows an environment under which only the taken choice ends.
`HostOrderAdmits` relates the two histories: adjacent host events of the
permitted choice may change places only when they belong to different
members of one taken site and the accesses they made do not overlap with a
write, until the history shows as the in-order one. A history shows each event
by its origin and kind, a host call that does not wait without its step's
accesses (`Event.proj`): those are the state the call reaches, which HOST-1
orders by, and a member's accumulation in the same step reaches its own copy
when taken, so the two choices' histories would otherwise differ where the
host observes nothing (`hostAccumulate`). Read on the taken execution, a pair
of accumulations of one cell is no conflict, as PAR-1 counts it.

## One reading

- PAR-1 line 7 and WAIT-3 line 2 said that a member or a starting call's
  callee "may wait", which no rule defined. The model read it as WAIT-1's
  declared kind, and item 1781 wrote that reading into WAIT-1: a member has no
  permission when it contains a waiting step, which is a waiting call, an
  atomic statement or a join of a started strand, and a starting call is a
  waiting call. The conformance cases agree
  (`wait3-neg-callee-does-not-wait`).

## An iteration that does not complete

PAR-2 line 6 gives the overlapped execution only the state-place observables
the in-order one has before that point, and leaves the other iterations' host
effects to HOST-1, whose line 3 lets an independent member produce them while
an earlier one never completes. `NonCompletingIteration` states both: the same
end and the same shared objects' states as an in-order execution, and its
history merged with `late` host effects of the site's later members.
`HostEffectsFollowSharedState` states the same merge for every execution,
final or not.

## The lead block of "Overlap permission"

The lines under a heading before its first rule are a block of their own,
here `LEAD.overlap-permission` (`Whitefoot/coverage.txt`). Its one line, the
whole paragraph, is marked above `Env`, `Control`, `startMembers`,
`stepStrand`, `stepBy`, `PermittedChoice` and `PermissionKeepsInOrder`. Each
sentence of it maps to these definitions:

| Sentence | Definitions |
| --- | --- |
| The machine executes each strand's steps one at a time in the order they define. | `stepStrand`, `stepBy`, `Reaches` |
| A permission is a licence an implementation may take within one strand, never an obligation. | `Env.overlap` and its default; `PermittedChoice` |
| A member is one statement of a block or one iteration of a counted loop, each, when overlapped, a strand of its own. | `Control.overlap`, `SiteView`, `startMembers` |
| Taking a permission changes no observable of the execution. | `PermissionKeepsInOrder`, `HostEffectsFollowSharedState`, `NonCompletingIteration` |

## Evidence in the fragment

- `Fixtures/Concurrency.lean` explores every interleaving (`explore`) of the
  overlap instances under both choices: two members writing their own parts,
  two reading one place, the reduction into one cell, members taking inputs
  and creating objects, a nested site with the outer site taken and not, two
  nested sites accumulating into one cell (`nestedAccumulation`), and a site
  in an atomic statement's block (`siteInStatement`).
  Each gives one final, the same under both choices. The last two show a
  taken member reaching what its starter reaches: when a taken member
  started with none of its starter's reach, the guards of both failed
  (tmp-proof-l12 run 47823154047 on 32af8abdf, against 47823153701 on
  a2fa2ea39). The race check reads the
  trace of one run of the taken choice (`raceFree`): members make no shared
  effect and start no strand of each other, so no order of EXEC-4 relates two
  members' accesses in any interleaving, and a conflict between them shows in
  every trace. Checking every interleaving's trace, at a cube of its length
  each, would take minutes of the build; the instances are kept to two steps a
  member for the same reason.
  The controls are refused by the judgment and, forced to overlap, race
  (`twoWriters`) or have a history `HostOrderAdmits` refuses (`sharedHosts`).
  Probes cover a guarded consumer, a claim between a guard's word read and
  its point, a guard that waits forever, and a binding join; and
  certificates: one whose steps a fact makes necessary, which holds and is
  not redundant although the derivation proves its obligation through that
  fact without them, since its basis does not decide it, one that fails, and
  one whose basis decides it, redundant with steps.
  Calls in members take their origin's inputs (`callInMember`), and a site not
  taken still counts (`twoSites`). Each instance a premise or condition of the
  statements leaves out has its machine behavior guarded: a stuck member after
  which a taken site's later member writes (`stuckMember`), members
  accumulating into a cell their code does not list, which race when taken
  (`accumulateInto`), a member at a waiting host call, which a taken site
  leaves stopped (`waitingMember`), two members that each start and join a
  context, which end only when taken (`spawnInMembers`), and members that
  overwrite a listed cell, whose copies combine to another value than the
  in-order one, while accumulating members leave the cell with one
  contribution from two starts (`putInto`). Host events carrying a member's
  accumulation show alike under both choices and are exchanged as
  `HostOrderAdmits` allows (`hostAccumulate`), and a close gives no state to
  a frozen value or a read-only statement's state (`closeIntoFrozen`,
  `closeInReadOnly`) while a writing statement's close does
  (`closeInStatement`). With the machine and the history before these
  changes, the guards of `hostAccumulate` and of both refused closes failed
  and every other guard passed (tmp-proof-l12 run 47832208736 on f4e341f0d,
  against 47832209350 on eadc19ff6).
- `Fixtures/ConcurrencyCases.lean` transcribes 31 cases: 23 rejects, 3
  accepts and 5 runs, the runs with starts, a guard and a frozen object. One,
  `share2-neg-waiting-host-call-in-atomic`, is a case the redesign adds, in the
  verdict ledger alone. `lake exe runs` computes each verdict and checks it
  against the overlay `check-spec-next.py --overlay` writes, the manifest with
  the ledger and the rule map laid over it, which part L13's probes read too;
  the overlay holds the cases a new-case entry adds. Three
  rejecting conditions have no transcribed case: SHARE-1's placement condition
  and PAR-3's ceiling have no case, and the cases that leave SHARE-2's binding
  unnamed (`share-neg-target-unused`, `share2-neg-waiting-host-call-in-atomic`)
  fail an earlier condition first.
  Cases whose verdict the redesign may change were left out, such as
  `range5-neg-nested-access-outer-element`.

## Size, on 2026-12-07

| Measure | Value |
| --- | --- |
| Lean lines of the part's library files (`Permission`, `Sharing`, `Concurrency`) | 1,283 |
| Lean lines the part added to L1's machine files, net | 365 |
| counted lines of chapter 12 (9 rules and the lead block) | 72, of which 5 are `Rejection: none.` and 4 the DIAG-4 stage line |
| Lean lines per counted line, the machine's lines included | 22.9 (26.2 per line that states behavior or a verdict) |
| statements | 16, 5 proved |
| fixture lines (`Fixtures/Concurrency.lean`, `Fixtures/ConcurrencyCases.lean`) | 1,310 |

Lines are counted as `wc -l` gives them, comments included, as in
`LEAN-L1.md`.
