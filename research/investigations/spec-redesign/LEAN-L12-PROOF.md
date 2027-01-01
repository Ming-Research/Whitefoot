# Part L12's proofs: what the statements need before they can be proved

This record is no longer appended to and its tables are not updated: new
work writes `LEAN-L12/<item>.md` beside it. `proof/Whitefoot/theorems.txt`,
which it names, is removed; `proof/Whitefoot/open/` and `lake exe theorems`
say which statements are proved (#1802).

Item 514 (P12) proves the statements part L12 wrote in
`proof/Whitefoot/Concurrency.lean` (`LEAN-L12.md` describes the part). This
note records what a reading of the model and fourteen machine-checked instances
showed before any proof was written: which statements are false as written
and why, the corrected premises proposed, the route of each proof, and how
the work divides. It is a research record on the day it names (2026-12-07);
proposals are marked as such, and it is deleted with `spec/next/` at the
switch. The owner's answer to item 514's question `split` took the division
of section 7: item 514 is block A, and each other block is the item section 7
names. Block A made the corrections of sections 1 to 3 in
`proof/Whitefoot/Concurrency.lean` and states the lemmas the blocks exchange in
`proof/Whitefoot/ConcurrencyLemmas.lean`; sections 6 and 7 name them as the
library does.

## 1. Instances the statements do not hold of

`proof/Fixtures/ConcurrencyCounterexamples.lean` holds each instance with
`#guard`s that decide, on the machine, that the instance meets the premises
its statement takes and not its conclusion. The first eight were checked by
the `proof` check of 72f780aa2 (run 47962315831); the last two by the `proof`
check of the commit that adds this note. Parts L4 and L2 then merged and
changed the machine (a creation carries the walk of its release,
`Control.scopeExit` replaces `Control.release`, a range reference is a value
of its own, and the trace records reference bindings and scope ends); the
instances were brought to that machine and all ten hold of it as before
(`proof` check of 460e887d1, run 47978249874). The last two rows,
`memberEnds` and `lateRelease`, were added after that and checked by the
`proof` check of d787d6c6f (run 47988113190); `shortOrder`, and `lateStuck`
of section 4, by the `proof` check of 7028e835a (run 47990191253). The last
two rows, `terminatedLocal` and `terminatedHosts`, came with part L6 (item
494), which gave the machine the host's termination [HOST-2], and that item
made their correction.

| Instance | Statement | What is at fault | Correction proposed |
| --- | --- | --- | --- |
| `coverGap` | `PermissionSeparates`, `ChapterTwelveRaceFree` | Premise `Covered` speaks only of executions that overlap nothing, so it says nothing of a member that no such execution reaches because an earlier member never returns; taken, that member executes | `Covered` is stated of the execution at hand (section 3) |
| `ownGap` | the same two | `pairOk` passes a pair when a view marks an access `own`, and no premise says that storage marked so is the member's own or that another member cannot name it | `Covered` splits each access into the member's own storage, decided on the machine, and storage a view place stands for, which is no member's own |
| `copyListed` | `PermissionSeparates`, `ChapterTwelveRaceFree` | A nested site lists, by its reserved name, the enclosing member's copy of a cell; each of the site's members reaches the cell through the enclosing site's cell, so its own redirect does not apply and both write that one copy | No step names a member's copy (`CopiesUnnamedIn`, section 3), which parts L2 and L4 give |
| `foreignBinding` | `StartedStrandIsolated`, `ChapterTwelveRaceFree` | A row may name any place, so a strand writes a binding of another strand's activation with no reference passed; `StartArgsAreValues` does not exclude it | A premise that a row names only its activation's bindings and what references it holds reach (`RowsStayLocal`, section 3), which part L4 gives |
| `markRelease` | `PermissionKeepsInOrder` (a) | The machine's copy of a marked cell holds the mark's value; a return that leaves a binding holding a value whose release does work is not defined, so a taken member that marks with such a value never returns | `Family.Lawful` of a mark asks that its constant's release does no work; an operation's carrier likewise |
| `hostBetween` | `PermissionKeepsInOrder` (b) | `MemberReordering` and `HostOrderAdmits` exchange only adjacent entries of two members, so two members' entries with another strand's entry between them never change places | Both exchange an entry of a member of a taken site with an adjacent entry of any origin outside that member (section 3) |
| `laterMemberState` | `NonCompletingIteration` | A later member of a site in an atomic statement's block writes the held state, which the store keeps; the statement asks every object's state to be the in-order one | The states compared are those of objects no strand holds and no late member created |
| `guardClaimed` | `GuardChangesOnlyByWrites` | A strand that waits because another statement holds its object is in the same stop as one that waits at a false guard, and a claim made meanwhile makes it read again after a step that makes no access | A premise that each word the guard read has the claim count it was read at |
| `guardPart` | `GuardChangesOnlyByWrites` | A word's claims are counted for the whole cell, so a claim of one part has a guard that read another part read its word again, though the claim's place overlaps no place the guard names | The premise on the words asks that the step write no part of a cell the guard read: the write's root is not the word's |
| the rows of the fixtures | `CellsLawful` and every statement that takes it | `AccRow.Lawful` asks the laws over every value of `Owned`; a row of the operation table has them at one type [OP-17], so no fixture row is lawful and the premise is not the rule's | `AccRow.Lawful` over a carrier, the values of the cell's type, closed under the row |
| `readOnlyRelease` | `ReadOnlyNeverWrites` | A row may copy a handle with no share, so releasing both copies ends the object's life inside the statement, and the release that end of life owes consumes the state | A premise that the object lives after the step; with part L4's count of handles the object lives while a statement holds it |
| `twoStuckSites` | `NonCompletingIteration` | `late` admits only later members of the one site the statement names; a second site with a member that does not complete has late host effects too | `late` admits `AfterIncomplete`, as `HostEffectsFollowSharedState` does |
| `memberEnds` | `NonCompletingIteration` | `Control.waits` does not list the step that ends the execution, so `SitesFaithful` lets a permitted member take it; after a member that does not complete it ends an execution that in order never ends | `Control.waits` lists `Control.endExecution`, the end being a waiting host call [HOST-2]; item 494's branch makes the same edit |
| `lateRelease` | `NonCompletingIteration` as this table proposes to correct it at `laterMemberState` | A later member that received an object's one handle ends it, and the object's state is released, though no strand holds the object and no late member created it | The states compared are those of objects no strand holds, that no late origin created and none of whose handles a late origin ended |
| `shortOrder` | `PermissionKeepsInOrder` (b), `HostEffectsFollowSharedState` | An order of the inputs with no entry left gives every strand its turn, so an execution may take more ordered effects than the order names; `MemberReordering` exchanges entries and adds none, and under the one-entry order no execution that overlaps nothing takes the first member's host effect | The three simulation statements and the reordering piece take `OrdersCover env m`, which EXEC-7 gives (the inputs of an execution are exactly these orders) and `InputsDetermineContexts` already takes |
| `terminatedLocal` | `PermissionKeepsInOrder` (b), `SerialMatchesInOrder` (b) | The host terminates the execution once a count of host effects has taken effect, whatever the strands hold; taken, both members of `localWrite` complete and the host terminates before the starter's join, which would drop their activations, while executed in order each member's activation goes at its return, so no final that overlaps nothing holds the same store | The statements that start from an execution of the permitted choice, and the pieces, take `¬ HostTerminated m`; of an execution the host terminated `TerminatedFollowsInOrder` speaks, which compares only the history and the end, and `Fixtures/HostTermination.lean` checks this case and `terminatedHosts` against it (`LEAN-L12/2091.md`) |
| `terminatedHosts` | `NonCompletingIteration`, `HostEffectsFollowSharedState`, `TakenReordersToSerial` | The termination's count includes the second member's host effect, taken while the first member, which the termination then cuts short, has not taken its own; executed in order the first member executes first, so every execution that overlaps nothing and has ended holds the first member's host event, which no history of the taken execution merged with late host events holds | the same |
| `divergentCell` | `SerialMatchesInOrder` (b), `HostEffectsFollowSharedState`, `NonCompletingIteration` | A member branches on its cell's value and never returns, so `CellsAccumulate`, which compares runs that return, asks nothing of it; taken, its copy starts at the identity and it makes another host call than in order | The statements take `MemberSite.Contributions`, which compares the two runs alone at every prefix, through `ChoiceFaithful` (section 3) |
| `copyRead` | `SerialMatchesInOrder` (b), `PermissionKeepsInOrder` (b) | A member reads the reserved name of its copy, a binding that exists only when the site is taken | `CopyNamesApart`, through `ChoiceFaithful` |
| `copyWrite` | `SerialMatchesInOrder`, `PermissionKeepsInOrder`, both directions of each | A member writes that name, which the join adds to the cell and which in order is a binding of the member's own | the same |
| `frozenTarget` | `SerialMatchesInOrder` (a), `PermissionKeepsInOrder` (a) | A site lists a frozen value as a cell, which no member touches; the join's write of it is not defined | `MemberSite.Targets`, through `ChoiceFaithful` |
| `nestedRelease` | `PermissionKeepsInOrder` (b) | Two members each end a handle of one frozen object, and the one that ends the last cleans the object up, ending the handles its value holds; in order that is the other member, and an exchange of entries keeps which origins an order names | `MemberReordering` keeps the order of handle ends only of a shared object and leaves a frozen or word object's free |
| `midCleanup` | `TakenReordersToSerial` | Where the taken execution stands in the middle of that cleanup no serial execution holds what it holds: the member that cleans up in order completes only once the cleanup is done | `Rearranged` compares whole machines only where no strand owes a step (`Machine.OwesNothing`), and the end, the shared states and the objects held everywhere |
| `hostAfter` | `NonCompletingIteration` | An order names an origin that ends no such handle, so the member stops in the cleanup before its host call, though in order the other member cleans up and the call is made; such inputs are those of no execution [EXEC-7] | The final execution ended or leaves no strand owing a step |
| `memberEndsBoth`, `contextEndsBoth` | `TakenReordersToSerial` | An order stops a strand in a frozen object's cleanup, after the same release ended a shared object's last handle; the serial part has to take that release, in serial order the strand then owes nothing, and it goes on to a host call | Piece 2 says that no serial step is left only where the final execution ended or no strand owes a step, as `NonCompletingIteration` does (`proof/Fixtures/CleanupCutByOrder.lean`) |
| `cutBeforeFirst` | `TakenReordersToSerial` | Another strand ends the execution after a later member's steps and before an earlier member's first; no step follows the end, so the late steps cannot come after the serial part | The late steps come before the step that ends the execution, which both sides take (`LateAside`) |
| `cutBeforeJoin` | `PermissionKeepsInOrder` (b), `SerialMatchesInOrder` (b) | Another strand ends the execution after every member completed and before the join, so both members' bindings are in the store; in order each member's leave it at its return | The stores are compared where every taken site is past its join and no strand owes a step (`Machine.Settled`), and `NonCompletingIteration` speaks of the other finals |
| `cutInCleanup` | `TakenReordersToSerial` | Another strand ends the execution in the middle of the cleanup of `midCleanup` | as `midCleanup`, at an ended machine too |
| `refInCell` | `SerialMatchesInOrder` | A taken member writes a reference into its copy, a whole binding, and in order the cell is a part of a value and holds none, so only the execution in order is stuck | `ChoiceFaithful` asks that no strand is stuck in any execution it speaks of (`proof/Fixtures/NestingLevels.lean`) |

**Object cleanup and executions cut short.** `proof/Fixtures/CleanupTransfer.lean`
holds the instances below. Each met the premises the pieces took before the
corrections and not a conclusion. `flatRelease`, two members that end
the handles of one frozen object that holds none, is the control.

| Instance | Statement | What is at fault | What answers it |
| --- | --- | --- | --- |
| `nestedRelease` | `PermissionKeepsInOrder` (b), `TakenReordersToSerial` | The member that ends a frozen object's last handle cleans it up, and in order that is another member, so the handles the object holds are ended by another origin, which no exchange of places in their orders gives | `MemberReordering` leaves the orders of the ends of a frozen or one-word object's handles free, and the cleanup may move between strands (section 6) |
| `nestedStuck` | `NonCompletingIteration` | The first member's cleanup released the state of an inner shared object, whose handle a later member's end left it to end; in order the state stays | `MembersEndNoOutsideShared` excludes it |
| `closesSee` | `HostEffectsFollowSharedState`, `PermissionKeepsInOrder` (b), and what [PAR-1] promises | A context's two closes see the ends of two members, the second member's and not the first's, which no in-order execution shows | `MembersEndNoOutsideShared` excludes it; the rule itself is a question for the owner |
| `midCleanup` of `nestedRelease` | `TakenReordersToSerial` at a machine that is not final | No serial execution and late steps hold half of a cleanup beside a second member that completed | The whole store is compared only where no strand owes a step |
| `hostAfter` | `NonCompletingIteration` | A given order blocks a cleanup step, which `Final` counts as an execution; in order the first member goes on to its host call | An execution whose orders block a cleanup is the order of none [EXEC-7] |
| `cutBeforeFirst` | `TakenReordersToSerial` | Another strand ends the execution after the second member completed and before the first took a step, and no late step follows an end | The machine before the ending step is rearranged |
| `cutBeforeJoin` | `PermissionKeepsInOrder` (b) | Another strand ends the execution before the join, with both members' bindings in the store | The whole store is compared only where every taken site joined |
| `cutInCleanup` | `TakenReordersToSerial` at an ended machine | As in mid cleanup, the execution ended | As in mid cleanup |

The last three end by `Control.endExecution` of another strand, which is no
termination by the host. `besideFlat`, `besideNested`, `cutBeside`,
`sharesInside`, `sharesBesideStatement` and `sharedFirst` (section 6) meet every
premise, and the pieces and the three statements hold of them. They hold of
`sharesInsideStuck` too, whose first member is stuck, so that `ChoiceFaithful`
is false of it; it meets the other premises. What an execution cut short still has of one that
overlaps nothing is its end, the state of every shared object no late step
touched, and its history without late effects (`cutMatched`).

Two more instances are of the statements of the moved cleanup, at the end of
`proof/Fixtures/DrainedSteps.lean` (`proof` check of 8121889cc, run
51512413275). `Machine.AlikeButCleanup` looks a name up, so it relates a drained
machine to one that lists a name twice, which no execution reaches and which a
step may still tell apart:

| Instance | Statement | What is at fault | What answers it |
| --- | --- | --- | --- |
| a second entry of a strand that holds an object | `DrainedStepsRespect` | The entry is hidden behind the first of its name; an atomic statement on the object takes effect at one machine and waits at the other | `Drained` asks `Machine.Distinct`: a machine lists each root, activation, object and strand once |
| a store that lists each root twice | `CleanupExpands` | The join of a site notes the end of a binding's scope twice, so the two labels are not alike | `CleanupExpands` takes `Machine.Distinct` and gives it of the machine after the step |

`closesSee` is a fault of [PAR-1]: the release of a handle of a shared object
is no access of the member that ends it. Each other instance is a premise the model's
statement left out, or, for `markRelease`, a place where the machine holds
more than WAIT-2 line 4 says (the copy "records whether the member marked the
cell"), or, for `memberEnds`, a waiting step the model's list left out.

Block A made each correction the table proposes, and each instance's probe
asserts what the corrected statement gives of it: the corrected premise's
decidable form is false on the instance, or the corrected conclusion holds of
it. `markRelease` was settled by correcting the machine to WAIT-2 line 4: a
member's copy of a cell records its contributions or its mark for the join
and is no value its return leaves behind (`Store.held`), so the taken choice
ends as the one that overlaps nothing does. The rows from `divergentCell` on
were found and corrected by items 833 and 834: the first four are in
`proof/Fixtures/ConcurrencyCounterexamples.lean`, where a guard shows the
premise named false of the instance, and the others in
`proof/Fixtures/CleanupTransfer.lean`, where the corrected pieces and the three
statements hold of each. The `proof` check of b7038b2aa (run 51370195256)
showed the first four against the statements as they were; that of 75e78afbd
(run 51385683786) passed with the corrected statements and every instance.
In two more of `CleanupTransfer.lean`, `nestedStuck` and `closesSee`, two
members each end a handle of one shared object they were given. A conclusion
still fails of each. `MembersEndNoOutsideShared` excludes both (section 6); of
the other premises, `ChoiceFaithful` excludes `nestedStuck`, whose first member
is stuck, and none excludes `closesSee`. The table and section 2 name the
premises as first written; the corrected ones are `CoveredIn`,
`SitesFaithfulIn`, `RowsStayLocalIn` and `CellsLawfulIn`.

## 2. Faults read from the definitions, and their instances

Each was inferred from the code. Block A wrote an instance of each before it
changed the statement, in `proof/Fixtures/ConcurrencyCounterexamples.lean`,
and each instance showed its fault; the premises named are the ones the
statements then took, and section 3 gives the corrections.

- `SitesFaithful` quantifies over executions that overlap nothing, like
  `Covered`. A site inside a later member of a taken site whose earlier
  member never returns is reached only when taken, so its listed cells and
  its waiting steps are unconstrained there. Instance `sitesGap`; corrected
  by `SitesFaithfulIn`, of every site the execution at hand passes.
- `GuardChangesOnlyByWrites`: a return ends an activation with no access, so
  a guard whose test reads a binding of another strand's callee activation
  is not defined after that return, where the statement concludes that the
  strand waits. Instance `guardForeign`; `RowsStayLocalIn` excludes it, its
  second clause being of a guard's reads.
- `PermissionKeepsInOrder` (a): `reduceCell` is not defined when a listed
  operation cell holds no value at the join, though in order a cell no member
  touches is never read; and a copy of an operation cell is a binding of the
  member's activation, so its value's release must do no work. Instances
  `emptyCell`, which `CellsLawfulIn` excludes by asking that a listed cell
  hold a value of its type where the site is reached, and `heapAccumulate`,
  which the correction of `markRelease` removes.
- `ChapterTwelveRaceFree` needs the count of handles on the store
  (`HandlesCountedIn`). In `uncountedStart` the starter gives a copy of a
  handle to a context without a share. The store then holds two handles
  and the object counts one. In `readBeforeEnd` the context reads the
  value while the handle is live. Every prefix passes the source checks
  but the read races with the starter's release. In other schedules
  the context can read after the count reaches zero and before the
  release. Those steps also fail `HandleSources` (section 4).
- `PermissionKeepsInOrder` (b) and the two statements after it compare an
  execution of the taken choice with one that overlaps nothing; a step of a
  strand outside the site that conflicts with two members' accesses (possible
  only for code `RowsStayLocalIn` or the count of handles excludes) gives a
  taken execution no in-order execution matches. They need the premises
  `ChapterTwelveRaceFree` takes, or that the taken execution's trace has no
  race. Instance `outsiderBetween`; the three statements take the premises
  `ChapterTwelveRaceFree` takes.

**Faults of the frame of reads and of the step labels (#825).**
`FrameRepeats` compares a step at two machines that agree on what it reads
(`ReadsAgree`). As block A stated it, `ReadsAgree` left out parts of what a
step reads, so `FrameRepeats` was false, and `StepLabel.Independent` admitted
two steps that do not exchange. The three frame blocks (#824, #825, #826) and
block X (#832) each met one of the faults. `proof/Fixtures/FrameReads.lean`
and `proof/Fixtures/ExchangeCounterexamples.lean` hold the instances, and
`proof/Fixtures/ExchangeUnsafe.lean` holds `wordParts`. There a
`#guard` states that the first form admits the pair and the corrected form
does not (`leftOut`, `mistaken`), and that the two exchange forms hold where
they failed.

| Instance | What the step reads or orders | Found by |
| --- | --- | --- |
| `claimedByAnother` | A step that finds a guard false and reads its words again makes no event. It reads the words' counts of claims, whether another strand holds the object, and what the test reads [SHARE-3] | #825 |
| `endedByAnother` | The drop of a replaced activation records the end of the scopes that have not ended, so it reads which have [REF-2] | #825 |
| `endedBeforeReturn` | A return does the same for the activation it leaves | #824 |
| `endedApart`, `tailApart` | A join does the same for the first activation of each strand it joins, which may have ended before | #826 |
| `entryApart` | A write of a component whose parent is an aggregate in one machine and a map in the other. The component exists and holds alike in both, but an entry of a map takes an `Option` value alone [PRE-1], so the write is stuck at the map | #825, in the proof of the row lemma |
| `effectBesideReread`, `guardBesideStatement` | The point or completion of a statement beside a guard's reread on the same object: before the completion the reread is not allowed | #825, #832 |
| `foreignScopeEnd` | A scope end that names a binding of the activation another strand's return ends | #832 |
| `thirdScopeEnd` | One strand ends the scope of the root's binding and another writes it whole. The two orders leave machines that differ only in which bindings have left scope, which the fixtures' decider of `Machine.Alike` did not compare | #825 |
| `writeBesideTest` | A write of a place a false test reads. In safe code the two steps do exchange, since the write cannot change the test's result without a race with the effect's reads. The label still orders them, because `ReadsAgree` compares the places a test reads | #825 |
| `returnBesideTest` | A return ends an activation whose binding another strand's false test reads. The reread makes no event and the return makes no access, so only the guard of one label and the activations of the other show it. The code is not safe, since the test is not defined after the return. The label orders the steps for the same reason | the review of #825 |
| `wordParts` | One strand's guard reads a part of a word while another claims another part of it. The places do not overlap, but the read records the count of claims of the whole word, which the claim raises, so the two orders leave the guard with different counts. No execution of the script is stuck or has a race within the fixture's bound | #832, in the proof of the exchange |

`entryApart` needs code that gives one place two types. A typed program has
none, but the frame statements take any code, and a premise on types would
reach every block that uses them.

## 3. The corrected premises

Block A made these corrections. `StepsFaithful` gathers the seven facts an
execution gives of its own steps (`CoveredIn`, `PositionReadsApart`,
`SitesFaithfulIn`, `RowsStayLocalIn`, `HandlesCountedIn` at every machine it
passed, `FirstFrameTailsIn` and `CopiesUnnamedIn`), and `LEAN-L12.md`'s table
of premises lists each premise with the part that gives it. Each but
`PositionReadsApart` has a decidable form, now in
`proof/Whitefoot/PremiseForms.lean` with a soundness lemma in
`PremiseFormsProof.lean`, that `proof/Fixtures/ConcurrencyPremises.lean` checks
true of the accurate scripts at every machine an execution passes through,
under both choices. `PositionReadsApart` holds of every view there
(`SitesOf.positionsApart`): the forms' places have no position words.

**The cover is a fact of one execution.** A premise over every execution of
one choice cannot be discharged by an induction on the length of an
execution, which is how part L14 will compose the effect cover (L6) with
this part: the cover of step n+1 needs the separation of the first n steps.
So `CoveredIn` in `proof/Whitefoot/Concurrency.lean` takes the trace at
hand. Its `AccessCovered` also applies to prospective accesses (section 4).
`OwnRoot` uses the actual root's origin. For a root outside this member,
the check first excludes every sibling's roots, then looks for a non-private
view access with sufficient write strength. An unresolved path still
passes that last path test. A resolved path must cover the concrete place,
or, for a read, one of the words that say where that place is
(`FootAccess.Covers`, [1920.md](S5-PREMISES/1920.md)).

The view covers program accesses. EXEC-2 also gives the machine a
separate step to release the object after the last handle ends. STOR-8
gives that release no effect entry. `Machine.objectReleaseAt` checks the
event at its index. The strand's immediately preceding event must be
`endOfLife o false` at the same origin, and the event must consume exactly
the root of that dead object with zero handles. A claim or an in-place
update's marked take cannot be a release. Other strands can run in
between. This follows the pending queue in `Interpreter.lean`'s `pendingStep` and
the release that `endOfLife` in `Objects.lean` puts first. The release of
the binding that held the handle still needs ordinary cover.

The cover is asked of taken members only (`CoveredIn`). A permitted choice may
take a site and execute one inside its member in order. The inner member's
accumulation then reaches the outer member's copy, which is no place of the
inner view and no storage of the inner member, so a cover of members executed
in order is false of a choice PAR-1 admits (`nestedAccumulation`, guarded in
`proof/Fixtures/ConcurrencyLemmas.lean`). Nothing separates members executed in
order, and no proof reads their cover.

A taken member's access under a listed cell reaches its copy, a binding of
its own activation, so it is `OwnRoot`. `SitesFaithfulIn` relates the
views to the actual execution under its choice. For a word read or claim,
`wordCallsIn` checks the declared calls of every member whose origin is a
prefix of the event's origin. Each view either reaches a one-word cell
under the graph that `Member.barred` uses or the word is private to that
member. For a taken entry, `MemberSite.unbarred` and
`SitesFaithfulIn.wordPrivate` give the private case. The call boundary
judgment of PAR-1 and PAR-2 never inspects a callee's body.

**A premise another part gives is a fact of the steps already taken.** Part
L4 merged on 2026-12-07 (PR664). Its statements using `RunPremises` hold
at a machine whose trace so far has no race. That predicate in `proof/Whitefoot/Realizes.lean`
takes `¬ Race m.trace` and names part L12 as the part that proves it. Part
L14 therefore composes the two parts by one induction on the execution: no
race in the first n steps gives part L4's facts of step n+1, these give part
L12's premises of the first n+1 steps, and those give no race in them. So a
premise of part L12 that another part gives is stated of the steps the
execution at hand already took (of its trace, or of a machine it left and
the step it took there), never of every store or of every reachable machine.
`CoveredIn` above has that form.

**The statements that compare results take other executions' facts.** Four
kinds of statement say that the taken choice gives the in-order result:
`PermissionKeepsInOrder`, `HostEffectsFollowSharedState`,
`NonCompletingIteration` and the pieces of their simulation (section 6). Each
speaks of an execution of another choice or in another order than the one at
hand, and its proof passes through those between them. The facts of the
execution at hand say nothing of these: a member may read another path there.
So these statements take `ChoiceFaithful`, the members' premises
(`MemberFacts`) at every machine of every execution that takes no more sites
than the choice at hand (`Env.Within`), whatever its orders. The widening is
of these statements alone.

`ChoiceFaithful` also asks that no strand is stuck at any of those machines.
Without it a choice may differ from the one below it in what is stuck:
`refInCell` (section 1) runs to its end when taken and is stuck in order. This
is no assumption about the source program. It is what the safety theorem
concludes of each of these executions (`SafeRunsUnderEnv`), so it excludes no
program that is safe. It also gives the comparisons that a step of either side
is defined.

Those executions have the inputs of the one at hand except the orders, and
the orders are enough to change which site a key of `Views` names. A key is
the origin that reaches a site and how many sites it reached before. In
`orderedSite` (`proof/Fixtures/ConcurrencyCounterexamples.lean`) the root
reads a shared state that another context writes and then branches: with its
statement first its site 0 has two members, and with the other's first three.
No view of a run fits both, so with one `V` for every execution the premise
would exclude such a program. `ChoiceFaithful` therefore asks for views, and
for what their places stand for, at each machine reached. The statements name
no views: their conclusions compare machines, and each statement of one
execution that their proofs use (`ChapterTwelveRaceFree`,
`TakenMemberStepsDefined`) takes the views of the machine it speaks of.

The induction above uses none of them. In `proof/Whitefoot/SafetyProof.lean`,
`racesExcluded` proves the absence of races by induction on the execution from
`ChapterTwelveRaceFree`, which takes `StepsFaithful` of the execution at hand,
and `ChaptersGiveSafety` composes the three safety theorems from that
statement, `CallStepsProgress` and the edges that led to each arrival
(`ArrivalPaths`, [2415.md](LEAN-L8/2415.md#what-replaced-the-statement)); its proof is complete
from those three. Neither names a statement of the simulation or
`ChoiceFaithful`: beside the files that state them, only those of blocks A, M1
and M2 and of the first overlap case do. In section 7 block R1, block R2 and the
three parts of R2, which prove `StartedStrandIsolated`, `PermissionSeparates` and
`ChapterTwelveRaceFree`, take none as a premise. The three hypotheses of `ChaptersGiveSafety` are open,
and their proofs must not take one either: `ChoiceFaithful` holds facts that
part L4 gives only where a trace has no race, so such a proof would assume
what the induction proves, that no strand is stuck included. Part L14 finishes the induction, for every choice
the permission admits, and then supplies `ChoiceFaithful` to these statements.

**Rows name what their activation holds.** As first proposed here,
`RowsStayLocal c` spoke of every point, activation, store and reach; by the
paragraph above part L4 cannot give that. It is restated of each step taken
(`RowsStayLocalIn`):
for every machine the execution left and the strand whose row it executed
there, the places the row's accesses and control name, and the places every
reference it writes or passes selects, are bindings of the frame's
activation, places a reference held by a binding of that activation **before
the row** selects
or places under one, or roots that are no binding. This is the shape part
L4's definitions already have: a static place's root selects a binding of
the frame's activation, the target or the elements of the reference such a
binding holds, a constant, or the state of the object whose handle such a
binding holds (`rootSel`, `proof/Whitefoot/Places.lean`), and a step of code
that realizes an accepted program makes its accesses at places its node's
locations select (`accessesMatch` in `RealizesProgram`). A reference is now a
target or a range of element places (`Held.targets`), so the premise reads
every place a reference selects. With `StartArgsAreValues` it gives the
invariant behind `StartedStrandIsolated`: every reference a binding of a
context's activations holds, and every destination a frame of its strands
holds, selects bindings of that context's own activations or no binding.

**Handles are counted.** `HandlesCountedIn m` equates each live object's
count to its handles in the store, unjoined results and the exit status
delivered by a context, plus the atomic statements on it that have begun
and not completed. A host termination leaves the count unchanged. `ChapterTwelveRaceFree`
takes it of every machine the execution passed. Part L4's
`ReleasedExactlyOnce` counts ends over the trace. That bound alone cannot
give the count in the store. [Block H](LEAN-L4.md#block-hs-parts) proves
`Realized.CountHandles` of every realized program in `countHandles` (items
1038 and 1798). Its conclusion supplies `StepsFaithful.counted` without
assuming race freedom. It takes reachable machine and frame agreement facts
with the second invariant (`Realized.AgreedRun`) at every reached machine,
and L2's `RowsKeepHandles`, `ExitsWalkTheirType` and `StartsWalkTheirType`.
A reachable machine there is one with the facts of the machines passed
(`Realized.Reached`), which `reached_of_realizes` gives together with the count,
from which functions wait, the fit of the states' contents, that the rows keep
the types of the handles they hand on (`RowsKeepHandleTypes`) and that no literal
holds a handle (`literalsWithoutHandles`) besides
([#1952](LEAN-L4/1952.md)).

**Separation at a certified loop.** Part L10 merged after this note was
first written (PR693): `SeparationSound` now takes the views and admits the
relations of a certificate's steps only at the site of the loop that carries
the certificate, and `CertificateGivesDisjointness` reads it so. The
corrected statements take it in that form.

**Accesses judged where both are made (#1753).** PAR-1 judges two accesses
with the facts each member itself establishes up to its access, the
conditions of its branches included, and none of a member before it. An
invariant of a loop inside the member, or what a call in it ensures, is such a
fact only where the obligations it rests on are derived so too: an inner
invariant that only the judged loop's header invariant preserves is false of
the iteration run alone, and with it as a fact the derivation would call two
writes of one element disjoint, which `SeparationSound` excludes. It speaks of
every site launched, one inside a member executed overlapped included, so a
fact that a member before the enclosing one establishes proves nothing there,
which PAR-1 now says. The
places `SeparationSound` speaks of are then those each member reaches when
run alone from the launch, which `Denotes` states; its statement and those
that take it are as they were. `SoloAccessesApart.lean` proves what this
gives of the machine (`SoloAccessesApart`): accesses of two different
members' runs alone from a taken launch, one of them a write, do not overlap
where no cell of the site covers both. It takes `SeparationSound`,
`PositionReadsApart`,
`ObligationsSound`, `PermittedChoice` and `SitesFaithfulIn`, and no fact of
a member before either. `Fixtures/SoloMembers.lean` shows, for members apart
from the machine, that an interleaving then makes no other accesses, so that
none conflict and no member is stuck. For the machine that step remains
`PermissionSeparates`', proved in `ConcurrencyProof/Separation.lean` from the
cover of the trace at hand, and `ChapterTwelveRaceFree`'s, which stays open.

**Orders and histories.** `MemberReordering` and `HostOrderAdmits` exchange
adjacent entries `a`, `b` when one executes for a member of a taken site and
the other's origin is neither under that member nor the origin that reached
the site (`OutsideMember`, `Exchangeable`), and, for histories, the two
events' accesses do not conflict. The origin that reached the site is
joining the members, so its entries come before the members' or after the
join in both choices. Another proper prefix of the member's origin is
outside: a starting call gives its strand an origin under the starter's
(`Interpreter.lean`, the control `start`), and a starter runs beside the
strand it started, so HOST-1 lets its host effects come between a member's
("another strand may produce host effects interleaved in any way with an
independent member"); the origin that reached an enclosing site takes no step
while the members run, so no exchange with it is needed.

**Laws at a type.** `AccRow.Lawful r T`: `T` holds the identity and is closed
under the row, and the laws hold on `T`. It asks nothing of release work: a
member's copy of a cell is the join's record and no value its return leaves
behind (`Store.held`, section 1).
`AccumulationRecombines`, `MarkRecombines` and `AccumulationAnyTree` take
their values in `T`, and all three are proved. `CellsLawfulIn` asks each
listed cell's family to be lawful at its type and, for an operation, the cell
to hold a value of that type where the site is reached (`Family.Holds`).
At a pending join whose target is a map entry, L3 must also give the
entry representation of the cell type (`Cell.EntryTypeAtJoin`, PRE-1 and
OP-4). Otherwise the abstract predicate `T` could admit a unit mark into
an Option cell. The join proof uses closure for an accumulation and the
declared value of a mark for its write. This condition applies only at
reached joins and requires no join to occur.

**A premise is added only where a rule gives it.** The model states the
rules' own sentences, so each premise above names the rule sentence that
gives it, and where none does the machine is corrected to the rule's words
instead. `markRelease` was such a case: PAR-4 and WAIT-2 line 4 put no
condition on the type of a mark ("the copy records whether the member marked
the cell"), so either a rule gives that a mark's value has no release work (a
value that reads no storage, by the rules of constants), or the machine's
copy is the join's record and not a value the member holds. Block A took the
second (`Store.held`, section 1). A premise neither a rule nor a
correction of the machine supports is a gap of the rule, reported for an item
of its own.

**The frame of reads and the labels, corrected (#825).** Each correction
follows from what the step function reads:

- `Machine.stepActs` gives the activations a step begins, ends, leaves, owes to
  drop or joins, and `Machine.guardReads` what a guard's test reads.
  `ReadsAgree`, the step's label and the fixtures' deciders use these two
  definitions.
- `ReadsAgree` compares, for each activation of `stepActs`, whether it exists,
  its bindings and which of them have left scope; for a step that tests a
  guard, its `guardReads`; and at each place an access names, also whether it
  is an entry of a map.
- It asks less where the step reads less. A strand is compared whole only where
  the step joins it, a child of a frame only by where its result goes, and
  the running activation only where the step leaves it. An object is compared
  by the fields the event reads: the count of claims at an access of its word,
  whether a handle is left where the event adds one, and otherwise its kind,
  life, handles and walk.
- `FrameRepeatsFor` also concludes that the activations of `stepActs` with
  their bindings and ended scopes, the members added and the walks of created
  objects are alike. It no longer says that a named object's record is the
  same, which is false once only the fields read are compared.
- `FrameFromEvents` says what a step makes of an object that existed and of
  every other binding's scope: both are computed from its events
  (`Obj.after`, `Machine.noteBindingEvent`).
- `StepLabel` carries `guard` and `acts`. In independent steps neither touches
  what the other's guard read, names a binding of an activation in the other's
  `acts`, or begins a new lifetime of a binding whose scope the other ends, and
  no guard read a binding of an activation in the other's `acts`
  (`StepLabel.Spares`). The last asks block M2b (#1870) to show that a guard's
  test reads no binding of an activation another strand's step begins, ends,
  leaves, drops or joins. `RowsStayLocalIn` keeps a test's reads local to its
  strand's frame, which should give it (inferred, no proof written).
- `StepLabel.Independent` also asks (#832) that where one step claims a word,
  the other accesses no part of that word. The clause compares the cell and not
  the places, as `GuardReads.Keeps` does for the words of a guard, because the
  count of claims is the cell's in the model's step rule; a source's guard reads
  no word [SHARE-2]. Without it both exchange statements
  are false (`wordParts`). It asks nothing more of code whose accesses are of
  whole words, since two of those at one word overlap.

`repeatsWithin` checks `FrameRepeats` at every two states of small scripts for
each class, with a number of pairs of different states that is not zero.
For the class of sites `sitesRepeat` asks for such a pair at each kind of
step: a site taken together, a site in order, a start, a join, the join of one
strand and the step of a joining strand.
`exchangesHold` checks that each of two independent steps leaves what the other
reads in agreement (`readsKeptAt`). These are enumerations within a bound and
no proof. `IndependentReads.independentReads` proves the last for every
execution (section 6), and
`FrameRepeated.repeats` proves `FrameRepeats` at every step (section 7).

Item #832 asked for seven changes before block X could be proved:

| Point | Answer | Why |
| --- | --- | --- |
| 1. The guard's object in the label | Adopted, but the end of a handle stays independent of a reread | The reread asks who holds the object and never reads its counts of handles; block M2b has fewer pairs to exclude |
| 2. A scope end of a foreign binding | Adopted | `foreignScopeEnd`, `thirdScopeEnd` |
| 3. The strands compared whole | Adopted: only the ones joined | A child's own step changes its record, so the first form said nothing of a starter beside its child |
| 4. The running activation | Adopted: only where the step leaves it | Any other step reads its bindings by accesses |
| 5. Objects by field, and the change of a record | Adopted | Two shares of one object, and a claim beside a share, exchange though each changes the record |
| 6. Missing conclusions | Adopted, in `FrameRepeatsFor` and `FrameFromEvents` | |
| 7. Activations and the guard's reads in the label | Adopted, but two scope ends of one root stay independent where neither step's activations hold it | Adding a root to the set of ended bindings commutes |

Three things were left to #1873, and section 6 says what it made of them: the
host's termination after one of two host effects, where `StepsExchangeDiamond`
was false (`oneHostEffect`); the counts `shared`, `hostDone` and `ends`, which
are in no conclusion of the frame statements; and the value of a whole array
of which two members each write one element.

## 4. A gap in PAR-1 itself

Read from the rule, not run. A later member's domain obligations are proved
in the state after the earlier members, so they may rest on a fact that
holds only because an earlier member returned: a postcondition of a call
that returns only when the fact holds, or a path condition after a branch
that never exits. PAR-1 judges only the pairs of accesses, so it permits

```
call check(n);     // ensures n < 10; loops forever when n >= 10
set y = A[n];      // A has 10 elements; the bound is proved from the ensures
```

(reads of `n` in both, one write of `y`). In order the second statement never
executes when `n >= 10`. Overlapped, PAR-2 line 5 and HOST-1 line 3 let it
execute while the first never completes, with `n` out of bounds. The same
holds across iterations through a loop invariant such as `i > 0 -> n < 10`.
The witness is independent of the compiler, and the implemented checker
granted it until item 839 (below). Chapter 12's statements do not say
that a taken member takes no step that is not defined; part L14's SAFE-1
needs it, and it is false until the rule asks that each member's obligations
hold in the state before the first member without the earlier members'
postconditions. Item 839 amended the rule; block A added the statement
(`TakenMemberStepsDefined`, open) with its premise named, so the gap stays
visible in the table.

The machine shows the same thing apart from any rule. In the fixture
`lateStuck` the first member never returns and the second member's first
step is not defined; the views permit the site; no machine an execution that
overlaps nothing passes through has a stuck strand, and taken the second
member is stuck (`proof` check of 7028e835a). No premise of part L12's
statements excludes it, and a cover over the trace cannot: a step that is
not defined makes no event. So `TakenMemberStepsDefined` takes a premise of
its own. Block A first wrote it as `MembersRunAlone`: each member of a taken
site, run alone under the execution's own choice from the machine at the
site, takes no step that is not defined and makes only accesses its view
covers. Item 839 replaced it, since that form says nothing of a member's
steps after a site inside it: run alone under a choice that takes that site,
the member waits at the site's join, its own members never running. In the
fixture `nestedLateStuck` the first member overlaps two members of its own
and then takes a step that is not defined; the premise as first written held,
the permission and the premises `premisesHold` decides held, and taken the
member was stuck after its join (`proof/Fixtures/ConcurrencyLemmas.lean`).

The amended PAR-1 derives each obligation of a member with no fact a member
before it establishes, and PAR-2 each obligation of an iteration with none
another iteration establishes. The model's judgment reads that verdict
(`Judges.obligations`, which `Member.barred` reads), and the premise is
`ObligationsSound` (`Concurrency.lean`): at each site the execution reaching
`m` passed, a member whose obligations the derivation proves, run alone and
overlapping nothing from the machine its site's step started it in, with
orders open, has defined steps. Its frames select the places it uses and
every enclosing taken view covers its program accesses. The premise applies at
the sites this execution passed. The derivation's facts hold of a site's
store only where the steps before it have no race, so parts L4
and L9 give it at each step of part L14's induction, as section 3 asks of a
premise another part gives. Both `lateStuck` and
`nestedLateStuck` fail it under judges that prove their stuck member's
obligations; under judges that do not, it holds and the amended judgment
permits neither site.

A proof of the statement follows a taken member's steps in the overlapped
execution by its steps run alone and in order. Where a site inside the
member is taken, that is a simulation of the inner site by its in-order
execution, which the three pieces of section 6 state only of whole
executions; and the places the member reads must be shown unwritten by
strands outside its site, which race freedom gives only of the accesses a
trace holds, while a step that is not defined holds none. Section 7 divides
this proof into five parts under #1031. Block Z joins their proofs to the
other blocks as in section 8.

### Testing the premise of the member statement

Can the premises of `TakenMemberStepsDefined` hold up to a stuck step?
Try the machine of `proof/Fixtures/MemberSteps.lean` on a nested accumulation
whose members overwrite the cell, a nonwaiting host effect ordered behind
another member's, a write to a common binding classified as private, and a
site with a missing member view. Compare the nested case with true addition,
the host case with open orders, the write with its actual ownership and the
short view with both members present. Also try a member reading a started
context's binding on its next step. Compare locality on the steps taken with
locality on the member's successful step alone with the orders open.
Discard an instance if a premise already rules it out, its schedule fails,
or the named step is defined.
The scripts test the implication over machine code. A defect of that
implication need not be a defect of the source rules.

**Result for #917.** All five assertions of `takenMembersDefined` failed
in [proof on d8cf3e28a](https://github.com/Ming-Research/Whitefoot/actions/runs/48962685437).
The [check on 80739c3ae](https://github.com/Ming-Research/Whitefoot/actions/runs/48963117479)
passed with each instance checking the premises and the specific failure
separately, and addition as a positive control. The last column gives the
step of a member that the named schedule leaves stuck. Each list in a
schedule is the id of the strand taking one successful step.

| Script | Schedule | Why the premise misses the step |
| --- | --- | --- |
| `badSum` | `[], [1], [1,0], [1,0], [1,1], [1,1], [1]` | The writes of 3 and 4 leave 4 in order. They overwrite private copies and the inner join leaves 7. Member `[1]` fails at `unexpected sum` on its first row after joining. |
| `ordered` | `[], [0], [1]` | Running alone, `[1]` never gets its turn for the nonwaiting host effect. After `[0]` takes its turn, `[1]` passes the effect and fails at `after host`. |
| `changed` | `[], [], [0]` | Both members have a reference to the starter's C. The write is marked `own`. Alone `[1]` reads 0. After the write of 1 it fails at `changed C`. |
| `lateStuck` with `missing` | `[]` | The empty list of views passes every pair comparison. The default view's obligations are unproved, so no solo run is required. Member `[1]` reads an empty binding. |
| `foreignRead` | `[], [], [2], [0]` | Context `[0]` writes its own x. Member `[2]` fails at `foreign x` on reading x by name. Its successful read alone violates locality, which is required only of actual steps. |

**Scope of the check.** These are executable instances and the following
argument from the definitions. The guards do not prove a negation in Lean.

* `afterSteps` uses `stepBy` from `Machine.start`. `failsAt` requires a taken
  key for the indicated strand and the exact `stepStrand` failure. None of
  the prefixes has a join that discards a strand record. Each successful
  step adds one to the stepping strand's `steps`, with fresh strands
  starting at zero. Thus no longer path reaches the same endpoint.
  `prefixesOk` enumerates through that length, including alternate orders,
  checking the four parts `StepsFaithful` had then and also the value check of
  `cellsHoldAt`. No object is created. Waiting controls occur in none of
  the members. The only cell index in any view is 0 in the inner site and
  every run view has at most two entries. Beyond those entries the default
  has no access, so the finite index checks suffice here.
* Interpret `den o n k p x` by `S.place o n k p = some x`. Each script
  denotes at most one path name, for which `pathJudges` proves no
  self-separation. No view is certified. Thus `SeparationSound` holds.
  The permission guards cover all distinct views including the empty
  default. The only starting call passes an owned integer whatever the
  activation or store. All environments use `Exhaust.never`.
* `oldObligations` in `proof/Fixtures/MemberSteps.lean` retains the original
  check of launches and solo prefixes to 30 steps. `oldMemberCover` and
  `siteChecks` without the shape constraint reproduce the other former
  premises. Each finite solo path here stops within six steps, the
  longest being the second member of `badSum` executing the site, two
  rows of each child and its return.
  The looping member only goes to its own point with no accesses, forever
  under no exhaustion. In the missing-view case no verdict is proved.
  These facts about the scripts are essential to the inference beyond the
  finite checks. In `foreignRead` the second host effect of `[2]` would be
  ordered after `[0]`'s. Opening orders at the same member start allows
  the successful foreign read, which its view covers. Locality still
  fails. In `ordered` opening orders alone exposes the stuck row.

**Why the changes have different scopes.** In `proof/Whitefoot/Permission.lean`,
`pairOk` trusts `own` and `runPermits` visits distinct pairs only. In
`Concurrency.lean`, the former `AccessCovered` let such a view access witness a
non-owned root and `SitesFaithfulIn` compared cell indices but never the
number of statements. This matters outside #917. The `writers` view of
`twoWriters` passed the permission and former execution checks despite both
recorded writes reaching the same binding. The two
origins are apart, contradicting the conclusion of `PermissionSeparates`.
The correction is shared. `AccessCovered` requires a non-private view access in
the non-owned case. `SiteView.fitsLaunch` matches the actual statements to
the view by index and length. `MemberSite.unbarred` uses the launch and
permission to obtain the check for each entry. A taken statement is
compared with index zero or one [PAR-1]. Iterations share one
view [PAR-2], even on a range with zero or one iteration. The comparison
of different paths stays the existing judgment.

The other corrections concern the member proof. `Env.inOrder` alone keeps
the orders that `stepBy` tests. Use `env.inOrder.unordered` without the
host's termination for the solo execution only (`Env.solo`), keeping the
actual launch, outcomes and values [EXEC-7]. The termination's count of
host effects [HOST-2] also counts strands that do not run there.
Require the places of each successful solo step to be selected by its
frame [REF-1, WAIT-3] and covered through the active enclosing members
[PAR-1], including accesses from the next step after any solo prefix.
Read the inputs and host results as values, with no reference into a
foreign activation [REF-3]. These are facts of the rows and their
derivation. The real prefix still needs its own cover. Extending a trace
by an assumed successful step to apply race freedom would assume the goal.

For `badSum`, even `CellsLawfulIn` at the sites and `CellsAccumulate`
together do not suffice. Addition here satisfies `addCodesLawful` in
`proof/Fixtures/ConcurrencyPremises.lean`. Under any `env.inOrder` from
the program start the first member loops and the only site reached lists
no cells. The inner site's writes violate [PAR-4] at the actual launch.
For example, the second overwrite leaves 4 from both 0 and 3, impossible
for addition of the same contribution. Use the existing family laws at
the sites passed and a local version of the two-start dataflow condition
at the entries of their members. Compare one member in order with itself
from two legal starts, including identity or unmarked, with the same
contributions, control and effects outside the cells. Keep the old values
and temporaries that carry them private to the accumulating writes. The
condition must cover the start through an enclosing redirection. It must
say nothing about an interleaving or the success of a join. Restrict this
addition to the member statement, sharing the family definitions with
the whole-execution proofs.

**Two further checks on the proposed premises.** Does rejecting a private
view as cover of a foreign location suffice when the writer's path is
unresolved? Try `ownGap` with an unresolved non-private write, and check
that an unresolved write can still cover a non-private target. Does
checking a cell at launch and covering solo steps protect a nested join
that has no contribution? Start an initialized operation cell, run two
children that leave their copies untouched, and compare a sibling consuming
the target after launch with a sibling leaving it alone. Discard a proposed
instance if the existing premises exclude that prefix or the expected
conflict or join failure does not occur.

Both assertions failed in [proof on ff6be2efa](https://github.com/Ming-Research/Whitefoot/actions/runs/48965729454).
The specific witnesses and their controls passed in
[proof on bd2cc4ad3](https://github.com/Ming-Research/Whitefoot/actions/runs/48965937691).

* In `unresolvedGap` the writer's view uses `none` and has `own = false`.
  The reader names its own parameter. The permission passes. The former
  versions of `coveredInB` and `memberCoveredB` accepted the unresolved
  write but rejected its resolved form. The execution is the racing
  `ownGap` of section 1.
  `PermissionSeparates` takes no row-locality premise, and its proof needs
  none. In the non-owned
  branch of `AccessCovered`, check that the concrete access root belongs
  to no member of this site before splitting on the view's place. A
  resolved covering place has this same root. An unresolved non-private
  access can still cover a non-private root, as in `keptSites` below.
* In `lostTarget` the root initializes C to 5 and launches two members.
  The schedule `[], [], [0], [1], [0,0], [0,1]` launches the nested site
  before `[1]` consumes C. Both children return with untouched identity
  copies. Member `[0]` fails at the join with `a reduced cell that holds
  no value`. Its solo execution makes no access to C. The checks cover
  every trace prefix of this endpoint through six steps. The strand
  step counts bound the path length, and appending events preserves the
  prefix. Consuming before launch would give a different trace and fail
  the launch check. In `keptTarget` the sibling leaves C alone, the join
  writes back 5, and the next row executes. The view in `lostSites`
  omits both accesses. At the same launch of `lostTarget`, `readOnlyTarget`
  covers the read of C but leaves the write uncovered, so the target check
  fails. Giving both outer members their writes to C covers the target
  and denies permission for the pair.

**Launch premise for #917.** At each taken site, `MemberSite.Targets` uses
`Cell.reductionAccesses` to derive prospective target accesses from the
cell list and the starter's reach [WAIT-2, PAR-4]. Each operation cell
requires a read and a write even with no contributions. A mark needs
write access. Require the rows and outer footprints to cover these uses
at each enclosing taken member [PAR-1], on the target reached through
the starter's existing redirections, before adding child redirections.
Use the post-row store for the cell's type and initial value
(`CellsLawfulIn`), and the place and ownership facts for its existence,
shape and admission under the starter's read and write holdings [EXEC-2,
EXEC-5]. These are launch facts, independent of any successful join event.

Carry those targets with the waiting starter in the prefix comparison.
The place proofs in section 7 protect them against outside steps from
launch to the current waiting position, even before a join is ready.
#1126 accounts for the inner members through redirection to fresh copies and the
accumulation dataflow restriction on overlapping accesses. It uses the
protected target facts, also across earlier reductions in the same join,
to establish that the concrete reads and writes succeed. #1135 carries
positions across intervening steps. The induction in #1132 uses
`MemberSuspension.waiting` to recover the comparison before a join.
Neither a successful solo access to the target nor a successful join is a premise.

### Checking the origins of references, handles and copies

Can an intervening context, an implicit handle argument or a program
binding at a copy's name invalidate the local comparison?
`proof/Fixtures/MemberOrigins.lean` checks the following on the machine.

* Give a context no arguments. After the launch let it bind a reference
  to the starter's C and write through it. Try the binding by a row,
  an input, both host controls and a claim. Check locality at the step
  that introduces the reference and compare forwarding a genuine parameter.
* Let one member release the last handle and another share by object id
  alone. Compare with reading the handle through a reference. Check the
  corresponding selection for a frozen read.
* Run a nested mark in order and overlapped. Try a parameter named
  `%copy0` and a direct write to that name. Compare an untouched cell and
  a write to the actual target that the machine redirects.

Discard a proposed instance if its current premises fail, its launch is
unavailable or its named failure cannot be reached.

The [check before correction](https://github.com/Ming-Research/Whitefoot/actions/runs/48971017213)
failed all ten rejection guards. The scheduled failures and positive
controls passed. These checks exercise the indicated premises on concrete
scripts. They leave the general proofs to the blocks in section 7.

**Reference sources.** After `[], [], []` the reader `[1]` can return
alone. Context `[0]` puts a reference to C in its binding, then writes 1
through it. The reader fails at `outside write`. The waiting host form
submits the call, the host produces its outcome and the context resumes.
Already after binding, `referencesStayB`
fails, and the actual write crosses the context boundary of
`StartedStrandIsolated`. Thus the correction belongs in the shared
`RowsStayLocalIn`. The former post-row store let the new reference justify
itself. `RowSources` uses the pre-row store for every selection, including
a reference forwarded within the row. It restricts claims to words, since
a claim records no reference binding. Input and host results must be
values at delivery. The same condition applies to each value written
through a host argument [HOST-3, REF-3]. In `immediateWrite` and
`waitingWrite` the outcome is ordinary but the host writes a reference
to C. Both fail the premise. Both pass when the host writes an integer.
For a waiting call the writes take effect at production, before resume,
so `RowsStayLocalIn` checks that host step using the outstanding call's
origin and number.

**Handle sources.** In `lastHandle false false` the second member alone
increases the count to two. After `[], [], [0], [0]` the first member
has released the last handle. The count is correctly zero and a share
fails. The object id in the share control produces no read of the
argument. `RowSources` requires `SelectsHandle` with `ReadIn` for every
link, both in actual rows and in `SoloRow`. A frozen read uses the reads
before it, a share the reads of the row. This puts the argument's
concrete place, and any intermediate frozen field, among the accesses
in the solo extension. Each is covered by the enclosing views and
compared by `MemberNeeds`. The view that includes the read of p
conflicts with the sibling's unresolved write.

**The last reader's cleanup.** In `MemberOrigins.frozenMembers true`
two members receive separate handles of the same frozen object. Their
read views permit overlap. Giving the second a write would deny it.
Each member run alone leaves one handle. In the interleaving, the second
member ends the last handle and releases the value. The first member
writes a private binding between those two cleanup steps. Its earlier
read conflicts with the consumption of the value. Each read precedes
that reader's handle end, both ends precede the end of life, and that
event precedes the release (EXEC-4). The trace has no race.

The [original checks](https://github.com/Ming-Research/Whitefoot/actions/runs/48977427194)
rejected cover after that release and rejected the solo obligation when
only one reader received a handle. `CoveredIn` and `ObligationsSound`
now use the same distinction from section 3. `Pending.programPlace`
uses the same whole-root and object-record check before the event.
`MemberResources` supplies the count, value and walk facts for pending
cleanup together with `StepsFaithful.counted`. Section 7 separates the
pending transfer from the row that queues it. Prospective reduction
accesses always need `AccessCovered`, since they come from the launch
and have no cleanup event.

`afterFrozenCleanup` exercises both release orders with the read path
resolved to the same frozen value. A [coverage probe](https://github.com/Ming-Research/Whitefoot/actions/runs/48978402330)
treated every write in a trace containing an end of life as cleanup.
Five checks caught it. They substitute a different strand, a write, a
subpath or a binding for the release, or repeat the consumption.

The original checks also show why actual reads need a handle source.
In `bareRead` the second member reads the value by object
identity after the last handle ends. The value is still present, the
counts agree and the read races with the release. `HandleSources` checks
the live object and earlier handle reads in the executing row or guard,
as it does for the solo row. `throughFrozen` checks the intermediate
handle too. Neither source check assumes an ordering between strands.

**One-word cells.** The same interval matters for the word of a
`DecisionCell`. In `MemberOrigins.lean`, `wordMembers` moves the only
handle to member 0. After its `endOfLife`, member 1 can still read the
word by identity or claim it. Member 0 then consumes the word. The
former site checks compared the launch and waiting steps, and the
view of member 1 covered its access. Neither view listed a call.
`wordWitness` checks the count and cover at every prefix and the exact
conflict in the full trace. The last consumption is outside SHARE-3's
order of shared effects. There is no EXEC-4 edge from the intervening
access to that consumption. A solo-row restriction cannot establish
this case of `ChapterTwelveRaceFree`, which takes `StepsFaithful`.

`checkWordSite` separates the two judgments. Omitting the call fails
`SitesFaithfulIn`. Listing a callable whose declared boundary reaches
the cell type satisfies that check and denies permission. In
`nestedWordSite` the event of member [1,1] needs both entries.
`wordCleanup` keeps an ordinary last release with empty views.
`Access.shared` distinguishes the two program effects from creation
and final consumption. All these events still participate in EXEC-4.

`wordContext` exhibits the same race with a started context and no
member at all. Even before the handle ends, that context has no handle
to select. `HandleSources` checks the earlier handle reads for words
as it does for frozen values. For guard words, `wordGuard` checks the
selection in the row that supplies the atomic header. The machine reads
the words later, in separate steps.

The [original premises](https://github.com/Ming-Research/Whitefoot/actions/runs/48982003111)
passed the race witnesses but failed nine rejection checks. Four exposed
missing call boundaries and five exposed missing handle sources in a
member, a started context or a guard. The [corrected premises](https://github.com/Ming-Research/Whitefoot/actions/runs/48982009781)
passed the same fixtures, including both race witnesses.

**A verdict returned by a callee.** The appendix gives
`decision_cell_new`, the read and the two claims. A function with no
arguments returning only `DecisionState` can use all of them on a fresh
local cell. In `privateVerdict false` the callee claims the word, reads
the verdict and releases the handle before returning the verdict. Requiring
the caller's type graph to reach `DecisionCell` for these events would
exclude even the sequential execution. The fixture checks the two choices
and the solo obligation independently.

`Machine.privateWord` checks the creating origin encoded in the object
identity (EXEC-2) and the location of handles in the store, strands and
end status (OWN-1, WAIT-3). `wordCallsIn` checks creation and each shared
access at every prefix. This keeps a handle that leaves the member and
later comes back visible to the judgment. In `privateVerdict true` the
extra handle in the caller's binding defeats privacy even though the
creator and the already recorded claim and read are the same. A word
can be private to an outer member and external to a nested one. Each
boundary is checked separately. `SoloRow` uses the isolated member's
origin. `MemberStorage` includes the live private word so that
`MemberNeeds` compares its value as well as the handle read. The read
and claim still count as shared effects for the turn check (SHARE-3).

**A handle in shared state.** In `MemberOrigins.indirectWord false` a
member creates W, keeps one handle and puts another in a new shared
object S. The member alone reads Open. A context started without
arguments can give the machine S's identity at `atomicBegin`. Once it
holds S, its read of S's state supplies a genuine handle for a claim
on W. The member then reads Written and stops at `outside claim`.
`indirectClaim` checks the isolated step, the intervening claim and the
exact failure, with the count and program cover at each prefix. Both
handles of W stay in roots the member created throughout the claim.

SHARE-2 requires reading the target handle before the statement holds
the state. `Control.handleSelected` checks the target against concrete
reads reachable from the frame before the row. EXEC-2 gives the same
source requirement for a share. These checks apply to every context,
including a context outside all overlap sites. `beginSource` distinguishes
the target's own handle from a different shared handle and a word handle.

Independently, `Store.handleContainers` starts at W and follows handles
back through the objects that contain them. Each round that adds an
object accounts for a distinct store root, so the number of roots
bounds the rounds even with cycles. `Machine.handlesConfined` checks
that the set is closed and every object in it has a creating origin
under the member. It checks outside bindings, results, exit status and
both begun and held statements for every object in the set (EXEC-2,
OWN-1, WAIT-3). The check at each prefix catches the statement even if
the context completes it in the claim step. In `indirectWord true` a
further object T holds the handle of S. A share of T to the other
context defeats confinement of W. Both depths admit the member's
isolated execution with all handles kept within the member.

**The guard's later read.** In `guardTransfer` the header reads the
handle of W and consumes it. A claim stores that handle in X. The
second context claims X to recover the handle, restores X's old value
and ends W's life. The first context reads W between that end and the
queued consumption. In the retry schedule it previously read W and
the other context also claimed W, so the false test restarts the guard.
`lateGuardRace` checks counts throughout both schedules and the exact
unordered conflict with cleanup. A header check alone misses both.

SHARE-3 confines a claim to the verdict. The part needed here is that
creation and claim cannot publish a handle or reference through a word
(`Control.receivesValue` and `RowEvent.validOrigin`). Separately,
`RowsStayLocalIn` checks `h.words[seen.length]?` when the strand takes
that read. `Machine.guardWordSource` requires the frame to retain a
handle to this live word, directly or through a selected reference
target (REF-1, SHARE-2, EXEC-2). A retry starts with an empty list of
observations and owes the same check. The fixture distinguishes a
lost path while the count remains positive, a dead object and a zero
count. `guardParameterAt` keeps the caller's handle and varies the
callee's reference. The full trace still determines races under EXEC-4.

**Private copies.** In `markCode` both the parameter and the direct write
leave C at 0 in order. Overlapped, a parameter called `%copy0` fills a
supposedly empty copy with 0. The direct write fills it with 1. Either
presence marks C at the join, and the next row fails at `unexpected mark`.
The direct write even passes the two-start test for writing a mark.

The machine alone allocates the names from `copyName`. L4 already excludes
machine names from source bindings (`machineName` in `Realizes.lean`).
`CopyNamesApart` requires the same distinction for the original operands
and parameters in this model. `Row.checkCopyNames` follows the row with
the same continuations and rejects direct uses before `redirectBy`. The
check is a premise about a successful row and leaves the interpreter
unchanged. A genuine reference to C still writes the redirected copy.

`MemberSite.Contributions` checks the actual initial copies against
`Family.initialCopy` and includes that store in `CopyStarts` without
reordering its roots. The other start can use the cell contents the
member would see in order. An operation starts with a typed value and
a mark can start absent or with a typed value. Both executions obey
the name restriction. This rules out naming a copy directly. The
field example below shows why the destination of a redirected access
also matters. The proof that the in-order execution follows those rows,
using protection of the other locations, belongs to the single-child
replay (#1165) and the ordered replay (#1158) in section 7.

### The local simulation for the member statement

The interfaces and the composition are in Lean. The four component
proofs remain open (section 7). `MemberFacts` collects the semantic
premises. The table in `LEAN-L12.md` identifies their sources.
`MemberSite.Contributions` compares prefixes from two starts of the
actual child's copies. It compares control, trace, origin counts,
objects and storage outside private bindings. It checks `Family.Leaves`
at return and excludes direct accesses to the starter's targets.
The comparison permits private temporaries to carry the old values.

The [before check](https://github.com/Ming-Research/Whitefoot/actions/runs/48966870932)
failed the nine new assertions on cover, launch shape, host order and
foreign selection. The [corrected check](https://github.com/Ming-Research/Whitefoot/actions/runs/48967551465)
passed them. In the [probe of the two-start and target checks](https://github.com/Ming-Research/Whitefoot/actions/runs/48968315809)
exactly the three assertions expecting the invalid cases to pass failed.
`innerAdds` detects the overwrite, `outerTarget` the missing target accesses
before any contribution and `targetAt` the missing initial value. The
controls exercise addition, marks and an unchanged target. In `nestedAdd`
both sites use the operation of `addCodesLawful` on C. Each of the four
members runs from its actual identity copy and from its sequential entry
value. The inner join writes 3 to the outer member's copy while C still
holds 7. Both choices return 13 after the sibling's contribution of 3.
These are finite observations of the scripts, not proofs of the interfaces.

The proof obligations divide as follows.

Induct on the finite path to the machine in the conclusion. Keep a solo
prefix from the launch of each live taken member, even when an earlier
member has no return. At a nested launch keep the starter's position
just before the in-order site and begin the children's comparisons from
the actual post-launch machine. During the join the starter either waits
legally or all children have completed. Keep each completed child's
finite solo execution for the latter case. Concatenate their translations
as frames on the starter in member order, dropping private activations
at return there and at join here. Use path separation for the non-cell
writes and the chain of `Family.Leaves` below for cells. Prove the target exists
and admits a write, all needed copies hold values, and reduction and
cleanup succeed before moving the starter past the join. The same
induction handles the first row after it. This argument needs no return
from an incomplete child and no termination theorem.

For a running member `MemberNeeds` takes the *successful solo step* as the source of
its prospective access list. Follow a change back to the step that made
it, including activation starts and ends. Compare a sibling's write at
the common enclosing site and use context isolation for bindings outside
it. Preserve place existence as well as the subvalue. Use exclusive
holding for shared state, a live handle for frozen reads and confinement
of private words under the PAR-1 boundary. Match counts by origin. Handle counts need
not be equal on the two sides. A last handle can leave a release owed
only on one side (`Objects.lean`, `endHandle` and `endOfLife`). Prove
those pending steps from the owned handles, live roots and release walks
[EXEC-2, EXEC-6], allowing cleanup steps without a matching user row.

For a running or pending step and a ready nested join, `MemberStepResult` uses one witness for
definedness and preservation. In the actual environment, produce `n` and
`effects` with `stepStrand c env m y = .next n effects`. This excludes a
stuck stop even when the effects are out of turn. Prove the successor
comparison for `commit n effects` conditional on
`stepInTurn env m y effects = true`. For an actual transition, rewriting
`stepBy` with that same equality recovers the turn and identifies the
committed successor (`MemberStepResult.preserved`). `MemberStepResult.defined`
discharges the safety conclusion without the turn premise. The converse information in
`stepBy_next` (`Determinism.lean`) alone loses that identification and
already requires a successful transition. An incomplete join waits legally.
After a completed join, apply the ordinary transfer to the continuation
using the restored comparison, including after intervening outside steps.

Neither `FrameRepeatsFor` nor `SerialMatchesInOrder` gives this induction.
The former requires reachability from the start under one choice and
agreement on whole records, the latter compares whole runs and their
observations. The solo start already contains a taken site. Reuse the
write and record frames on the actual path and prove local row transfer
on the relevant projections. Do not assume `SafeRuns`, equal stores
after an inner join, or that the actual next step has an event. The
other chapters' row, type and derivation premises still need discharge
in the safety theorem. In particular the current L4 realization covers
one strand (`LEAN-L4.md`, `controlMatches`) and `stepRealizes` alone
accepts a stuck result. It cannot supply the proposed transfer theorem.

### What can be proved before the next step (#1032)

Can a write on the actual path be compared with a prospective access
without an actual next step or a successful join? The tests of the proof
route excluded a common trace, equality of whole parent aggregates and
equal handle counts across executions. The [first Lean check](https://github.com/Ming-Research/Whitefoot/actions/runs/48995446563)
left two goals in the final slot comparison. The [second check](https://github.com/Ming-Research/Whitefoot/actions/runs/48996058955)
passed after expressing that comparison through the parent's width.
The [checked lemmas](https://github.com/Ming-Research/Whitefoot/blob/b48b927a47dedae2abba41b2b9c8972e0f4f6be8/proof/Whitefoot/ConcurrencyProof/MemberPlaces.lean)
are in `Kernel.MemberPlaceProbe` at that revision. They prove the local
implications below. At that revision the applications to arbitrary reachable
steps were proposals. No instance here refutes `MemberPlacesStable`.

**Two machines.** `different_runs` takes two `AccessCovered` proofs.
Each machine must list the other direct member of the common launch.
The members' private roots must be disjoint. The other access writes.
Given the permitted pairs, sound separation and the meaning of the
listed cells, it suffices that no original cell covers the prospective
access. Indeed, in the accumulation case the prospective view access
has a cell number. The launch fixes its place and every denotation of
that place. Its concrete cover would put the access under that cell.
An unresolved access cannot supply that cover. For the ordinary pair
the two covers descend from disjoint denotations
(`ov_apart_of_covers` in `OwnProofs/Overlap.lean`), or a read's from a
word of its place, which the other's written place does not overlap
(`PositionReadsApart`).

`redirected_away` proves the required exclusion for any operand passed
through a redirect list containing that cell, provided the original
cell has a program name and every destination has a copy name. If the
lookup misses, the cell did not cover the operand. If it hits, even
at a different entry, the result has a copy name. Only one side needs
this argument. At the common outer launch use `CopyNamesApart` on its
control and `startMembers` for the destinations. Keep the inherited
suffix through nested launches. At a waiting starter the relevant
redirect list is the starter's, before the new children.

**Ordinary places (#1121).** In `MemberOrdinaryPlaces.lean`, `protect`
gets the common launch and the two indices from `MemberHistory.outside`.
`differentRuns` compares the prospective cover with the cover of the
actual write or consumption at that launch. `permittedPairs` extracts
`pairOk` from `runPermits` using the launch length, or from `loopPermits`.
For a certified loop it uses
`steps_hold_of_certificate` and `pairOk_of_firstOverlapping_none`
in `ConcurrencyProof/Judgments.lean`, with the same relations in
`SeparationSound`. Obtain the cell and its denotation from
`SitesFaithfulIn`. Specializing `PermissionSeparates` would require
both events to occur in one trace, which a launch target need never do.

An activation can start or end without a write to the observed binding.
`advances` in `MemberOrdinaryControl.lean` accounts for each successful
step of a strand or of the host, including a starter dropping completed
children's activations and a discarded result's queued activation drop.
The host's production writes only at places the waiting strand's row
selected, which `RowsStayLocalIn` makes local to that strand. A
termination cannot lie on the path, because the member's endpoint has not
ended. Each changed activation's origin extends the stepping origin. In
the sibling case this makes the binding private to the other branch,
which the prospective cover excludes.

Across contexts, `onPath` in `MemberOrdinaryPath.lean` first proves that
member records and context identities persist. A second induction uses
the contexts at the endpoint to classify references, saved destinations,
queued releases and redirects along the path. A started context receives
only values. The proof tracks the holder of shared state and rules out a
second holder at atomic entry. `HeldLive.lean` uses the handle count at
each step to keep held objects live. Thus an outside context can neither change an
ordinary binding the member can reach nor write its held state.

`pending` selects the possible write in each cell's reduction accesses
at the launch, using the starter's redirects. It applies `protect` to
every outside step from the launch result to the waiting position.
This covers the old value read by an operation with no contributions
and a mark that issues no write.

**An empty slot.** The example after `put_exists` reads slot 1 of
aggregates with two vacant slots and with just one. Both lookups give
`none`. Only the former slot exists. This compares two stores, with
no assertion that an outside step connects them. `put_held` in
`ConcurrencyProof/MemberPlaceFrame.lean` proves that a successful update
preserves the shape, occupancy, heap bit, tag and child count, wherever
the written path does not cover the observed path. This includes the
proper ancestors of a changed field. Applying it to every prefix and
the last index proves `put_exists` without assuming the parent value
unchanged. It uses the single-part update lemmas in
`OpProof/WindowFacts.lean`.

With existence, `put_observe` keeps `Store.observe` at every path a write
does not cover. Equal observations at every path under a place give
`PlaceAgrees` there (`observe_agrees`), without assuming `FrameWrites`.

`Progress` follows the trace suffix from the start of one step. Each
store update keeps the observation of every path that no write or
consumption in that suffix covers, for roots live at both ends. A place
outside the footprint has no such write at or below it, since a write
covering a path under it would overlap it (`ov_apart_of_covers`), so
`Progress.finish` gives its agreement. Within a step the activation
and child counters only grow. Each binding that a call, a tail transfer,
a start or a member begins is therefore outside the set live on entry,
even after an earlier drop in the same step. A return, a join or an owed
drop removes only bindings of the activations it drops. Outside the
footprint activation membership is unchanged, and `RootsExist` ensures
that a binding absent at both ends holds no value at either end. The walk
over every kind of step (`StepWalk`, `HostWalk`) carries `Progress`
through a step of any source. This includes the host's production of an
outcome, whose writes are recorded events marked as the host's, and its
termination, which changes no store.

**Earlier reads.** `selected_live` inducts on `SelectsHandle`. Its base
requires agreement at the selected binding or held state. Its frozen
case requires agreement at a selected frozen field only given actual
liveness of the preceding object's identity. In each case `stored_live`
lifts a handle in a subvalue to a stored root and uses
`MemberResources` there. The result is actual liveness of the selected
object. It says nothing about its kind or the equality of handle counts.

Instantiate the source predicate with `ReadIn` on the earlier accesses
of `SoloRow`. Turn those accesses into needs of the same successful solo
step. For each frozen link, `HandleSources` also gives isolated liveness.
Trace the object back to the launch or a creation under this member in
the isolated execution. This excludes first creation by an outsider.
Actual liveness at the endpoint excludes a prior end and cleanup by
freshness and persistence of dead records. Apply `FrozenNeverChanges`
only on intervals with the object already present and its frozen kind
established. Account separately for absence and other kinds by the
machine's creation and release rules. A creation access itself has no
earlier handle read. Its fresh identity uses the member's origin count.

For a word, recover confinement in the actual machine before a possible
claim from the creation event and `wordCallsIn` at that prefix. Follow
the claimant's handle selection backwards through the closed set in
`handlesConfined`. An outside strand could neither read a private
binding nor hold a container in that set. This requires excluding
outside **reads** of private bindings too. The isolated word's
confinement alone would say nothing about the claimant.

**Applying the local results.** For any intervening step concatenate
the prefix to the launch, the segment to the step and the suffix to the
endpoint. Keep the unfinished member and its chain of joining starters
on this path. Distinguish a separate started context from another branch
of an enclosing taken site. In the latter case keep the direct siblings
at the divergence, even if an in-order frame supplies the current origin.
In the former use value-only starts and context isolation. A binding
selected through a suspended frame also needs the lifetime of that
frame, since an activation end need not emit a write. For held state
retain the actual holder along the chain and use exclusive holding
across contexts, with the ordinary pair judgment inside a shared block.

First establish protection of the current frame's own bindings. Then
`MemberPosition.control` compares their contents, so a pre-row reference
in `LocalTo` can be read in the actual frame. Handle saved return
destinations and queued program releases at their origins, using the
equality of frames and filtered queues. Extend `StepsAlone` by the
successful isolated step for `ObligationsSound` and its enclosing cover.
For a waiting starter use `MemberSite.Targets` at the actual launch.
Neither argument takes the finite-prefix comparison as a premise.

### Which frozen values must agree at a member position?

The former `MemberStepTransfers` failed at the last reader's cleanup.
The step was defined, but an unused reference made the comparison
require a released frozen value to equal the retained solo value.
The [proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/49002613314/job/150722663492)
at `a73e71fd2c978d70be65856b3fffdfa95ab4f5aa` checked
`refutes_transfer : ¬ MemberStepTransfers` in
`proof/Fixtures/MemberTransfer.lean` against the original definitions.
This is a defect in the simulation statement. The example makes no
claim that a Whitefoot program can get stuck.

The deciding test for #1033 distinguishes a change to the comparison
from requiring ownership at the committed successor. Leave one
handle in the starter's binding. Give both members a reference to that
binding and the second member its own handle. The first releases the
starter's handle. The second never reads the reference. It releases its
own handle and cleans up the object. Alone, it would leave the starter's
handle and the value intact. Check the step that consumes the frozen
value, with ownership and counting also at its successor. Reject a
counterexample if any premise fails, any outside step on a path to the
successor changes the frozen value, or any isolated position can serve
as the successor comparison. Test the proof statements on the machine
without assuming that a source program gives those rows.

**Plain write (diagnostic, inferred from the definitions).** This
variant has a separate ownership failure. Use `frozenMembers true` in
`proof/Fixtures/MemberOrigins.lean`, X = `[0]`, Y = `[1]`. At point
`(1, 2)` leave X's continuation unchanged. For Y use these two rows,
with `act` the activation of the running frame.

```lean
fun act => .write (v act "extra") (.owned (.handle firstObject))
  (.finish (.goto (1, 3)))
fun act => .consume (v act "extra") fun _ => .finish (.ret [])
```

Use `takeAll`, `pathJudges`, the run of `twoReaders` at every site,
empty denotation and an unrestricted cell type. There are no placed
accesses to separate. Both unresolved accesses are reads. At the
machine of `afterFrozenCleanup X Y`, X has yet to write `done`.
Alone from the launch Y has read the object, scheduled the release and
released its handle. The actual Y has additionally ended the object's
life and consumed its value. Both are at `(1, 2)`.

* The actual prefix starts with creation, share after reading the first
  handle, and transfer of both handles to the members. The two program
  releases end them in order, with the count equal to the remaining
  handles. The end of life has no receiver and has the recorded walk
  and root. The release of that root immediately follows on Y. It meets
  `objectReleaseAt`. Each read of the value follows a read of the local
  handle and is covered. Each other member access is private.
* Neither member can wait or start a context. Both solo paths run to
  completion, including the consumption before Y's return. The write
  is neither a claim nor a share. `RowSources` checks no origin for
  this owned value. No solo handle balance is required. With no cells,
  every copy start has exactly the launch store, so each path
  witnesses its own contribution comparison. No operand names a copy.
* The frames, origin counts and pending program releases agree. The
  difference at X's binding is witnessed by X's outside release.
  Strict subpaths of a handle hold nothing and do not exist on either
  side. No Y frame can select the frozen object yet. All places needed
  by the solo write are in Y's activation and agree.
* In the successor the only matching solo point is `(1, 3)`. The only
  launch was the transfer of the two handles. On every path to this
  successor the recorded ends fix their order, X first. The starter
  cannot join while Y is running and X cannot have returned at this
  endpoint. X's read and release preserve the frozen value. Y's own
  consumption is inside. The new local handle selects the retained
  solo value. Agreement at its root would equate `none` with the value
  of `u8 3`. The actual write violates `MemberResources` at the new
  endpoint because the object is dead.

**Unused parameter (checked in Lean).** A smaller test of the same comparison needs no
fabricated handle. Create a frozen unit in A, read A and share into B.
Consume B into Y's local H at a taken launch. Pass `ref A` as parameter
R to both X and Y. Each runs a scope exit, X scheduling the release of
A and Y the release of H, using `Owned.handles`. Each continuation is an
immediate host outcome into R followed by a return without a value. Use
the default unit outcome, handle order `[X, Y]` and host order `[[2]]`.
The latter keeps both continuations out of turn on the actual path.
Solo execution opens both orders. `MemberFacts` has no `OrdersCover`
premise.

The following table gives the entire graph from this launch under
`stepBy`. Each edge names the executing member. A blank means no step
for that member. The starter waits throughout and no other strand has
an entry. In `Fixtures/MemberTransfer.lean`, `on_graph` proves closure
by induction on `Reaches`. The proof of `step_graph` uses
`stepStrand_next_shape` to restrict each successful step to a listed
strand. Both orders of scheduling releases arrive at the same machine.
The two scope exits have empty end lists.

| Machine | X | Y |
| --- | --- | --- |
| launched | A queued | H queued |
| A queued | A released | both queued |
| H queued | both queued | |
| both queued | only H left | |
| A released | | only H left |
| only H left | | last end |
| last end | | life ended |
| life ended | | value consumed |
| value consumed | | |

Here “A released” precedes Y's scope exit. “Only H left” includes it.
For each member the entire solo path is launch, own release queued,
own handle released, host outcome, return. The fixture checks the paths
by induction on `StepsAlone`, including the completed case.

* Use X's one unresolved write and Y's empty view. X reaches A through
  R in the pre-row store. Y never accesses A. Reference arguments at
  launch refer to a binding of the starter. Host destinations and H
  are private. The only nonprivate member program access is X's
  consumption. The argument for the other premises is as above, now
  also through the successor. In particular the references contain no
  handles, the last handle ends with count zero, and neither a handle
  nor an owed release remains after consumption.
* At “life ended” compare Y with its solo position after its handle
  release. Its actual head is a release of the whole dead root and
  filters out. Its solo queue is empty. The frozen root still holds
  unit in both stores. Only A differs, as witnessed by X's release.
  The solo step needs Y's bindings including R, which holds the same
  reference. It needs no value from A. The consumption is in turn.
* No outside edge in the table changes the frozen value. After the
  consumption, the actual strand is running. The queued solo position
  still owes a program release, and only the position just after it
  has both the required frames and an empty queue. There R selects A
  by `LocalTo` and A selects the frozen root by `SelectsHandle.selected`
  with the unrestricted source predicate. That root still holds unit.
  The actual root holds nothing. Thus even a condition on the committed
  successor's full `MemberFacts` would leave this comparison to prove.
  Every handle in this instance comes from creation or share.

**Evidence independent of the comparison.** The fixture proves
`MemberFacts` at “life ended” and “value consumed” in `beforeFacts` and
`afterFacts`. At the former, `selectedBefore` gives the agreement used
in the old position and `prospective` covers every `MemberNeeds` place.
The original refutation applied `MemberStepResult.preserved` to
`committed`, the actual step between these machines.

At “value consumed” the running mode excludes waiting (`no_wait`).
For every launch and solo execution matching the actual strand,
origin counts and `MemberControl`, `mismatch` exhibits a place satisfying
`MemberStorage` and `OutsidePreserves` where `PlaceAgrees` fails.
It quantifies over these conditions directly, so it assumes no
successor agreement. The solo execution ending just after Y releases H
is one such `candidate`. The proof of `frozen_protected` covers all
paths to this endpoint.

**Lifetime and selection.** In `ConcurrencyLemmas.lean`, `MemberPosition`
uses `MemberRetained`. Under `OutsidePreserves`, frozen values agree
while neither machine records the object's life as ended, even when
the current frame cannot select them. This preserves agreement across
a change of frame. Ordinary places and held state keep their existing
tests. Words were first kept by their confinement at the isolated machine;
#1602 compares them by lifetime too (section on #1162, **What #1602 found**). `MemberNeeds` still uses `MemberStorage` for
prospective selection. In the fixture `afterPosition` uses the same
candidate. The separate `protectedLive` check rules out a difference
at a protected live frozen value even without a current selection.
`Cleaned.agrees` in `ReplayCleanup.lean` shows that cleanup of a dead root
changes nothing still compared, and `OtherStep.Life` that a dead record
persists. The row proof will need to show that creation installs the same
root.

In `ConcurrencyProof/MemberHandles.lean`, `selectedHandleOfReads` follows
concrete reads by induction on `SelectsHandle`, from a binding or held
state through intermediate frozen fields. `selectedHandle` applies this
induction when all the source reads have outside protection. Agreement
at a source gives an actual stored handle under the same root by
`Store.handleAtRoot`. `MemberResources` gives a live object and
`HandlesCountedIn` gives positive multiplicity. For `frozenAccess`,
`HandleSources` supplies earlier reads and the isolated `liveRoot`.
`ObjectRetained.of_handle` combines the two lifetime facts at each
frozen link. For `shareSource` the selection uses the whole row's reads.
The place proofs of section 7 supply protection against outside writes.

**The pending proof (#1125).** `memberPendingTransfers` in
`ConcurrencyProof/MemberPending.lean` proves `MemberPendingTransfers`. A
release can end several handles of one object. `walkBound` counts the
occurrences in the walk, using its permutation of the value's handles from
`MemberResources`, and `walk_count` in `OwnProofs/HandleCount.lean` bounds
them by what the store holds before the release. `endHandlesOk`, there too,
then ends them by induction, one occurrence at each step. The place can be cleared
because it exists (`StorePut.putDefined`). For an end of life the
receiver, walk and root come from `MemberResources`.

The actual side takes one step. If the head is object cleanup, the run
alone stays. If the head is a program release or a drop, the run alone
has the same head, and `needs` or the agreement at the member's own
bindings makes its step the same change (`MemberEdits.Edited`). The run alone then takes the
cleanup that step may have queued, up to its next program place or an
empty queue (`settle`). That ends because a cleanup step lowers the weight
of the live records plus the length of the queue: an end of life clears a
live flag and may queue one release, and a release queues only ends of
life. The cleanup step itself is `cleanupStep` in `ReplayCleanup.lean`,
which `memberReplayCleanup_of` uses too.

Neither side's cleanup reaches a place still compared, since it changes
only the root of a dead object. Nor does it reclassify a pending program
release: an object the member's statement writes counts its holder's
handle, so it stays live (`filterTail`). `soloHeld` gives that count in
the run alone: a holder there is the member itself or a strand it inherited
the object from at its start (`SoloHeld.keptAlong`).

### A field inside a second cell (#1034)

**Question.** Does the comparison from two starts of the child's copies
also justify replacing a copy by its target on the starter's stack?
Compare two launches in `Probe.MemberSteps.NestedField`. Both mark the
first field of a pair in the outer member. The inner member writes that
field. One inner site marks the same field. The other accumulates the
pair, with a single possible value, so its operation is lawful even
though it is no operation of the draft's table. The statement quantifies
over such rows. The question concerns the Lean premises alone.

Check the launch, the isolated executions including varied copy starts,
and the actual steps up to the ready join. Compare the field's outer
copy at the continuation on the two paths and try the next read. If
either launch fails a premise it gives no counterexample. If the copies
agree and the read succeeds in both cases the proposed distinction has
no evidence here. A difference under the premises rules out the proposed
translation with those premises.

**The executable witness.** In the [first check](https://github.com/Ming-Research/Whitefoot/actions/runs/48994874964/job/150697598638)
only the two assertions for the pair failed, equality at the outer copy
and the existence of a step after the join. The [retained checks](https://github.com/Ming-Research/Whitefoot/actions/runs/48996358671/job/150702404881)
confirm the two destinations, the absent mark and the exact read failure,
and keep the successful same-field case. Both sites are taken. The
schedule to the ready join is `[], [0], [0,0], [0,1]`. The starter
`[0]` next joins. The first child writes 1 to field 0 of A, the second
returns without writing. The two paths use the same code.

| Inner cell | Write with a child copy | Reduction target on the starter | Write on the starter in order |
| --- | --- | --- | --- |
| A.0 | whole child copy | outer copy of A.0 | outer copy of A.0 |
| A | field 0 of child copy | original A | outer copy of A.0 |

`Place.redirectBy` takes the first covering entry. In the second row
the child has A before A.0, while the starter has only A.0. Applying
the suffix `[0]` to the reduction target A gives A.0 in the original
record. The join leaves A at (1, 1) and the outer mark absent. In order
the write sets the outer mark. The next read distinguishes the two.

**Why the old premises admit the pair.** These are finite machine checks
and an argument about the quantifiers, not a Lean proof of the negation.

* Use the singleton type containing (1, 1) for A and the singleton
  containing 1 for A.0. `singletonLawful` proves the operation laws.
  The operation has only the pair as identity, contribution and result.
  The outer mark can start absent or at 1. The target checks use the
  post-row store. Both cell lists have length one. Each member with
  accesses has a partner with none. The outer writer lists A as well
  as A.0. The only paths with denotations are comparable by prefix,
  so the judge proves no false separation. All other views are empty.
* No row starts a context, names a copy or carries a handle. There is
  no exhaustion, pending work, object or ordered effect. The reference
  to A passes through the starter's parameter. The executable checks
  cover every prefix through the ready join, including both launch
  views and the solo obligations. Each step increments its strand's
  count. No more steps can reach this machine with those counts.
* For each new member `starts` compares the actual store to each possible
  reinstallation of its one copy. Every isolated path runs to completion.
  Equalities through the actual start give the comparisons between the
  reinstalled starts. Neither child touches the starter's reduction
  target in isolation. The outer writer always leaves 1 in isolation
  and its sibling always leaves its start. The two inner copies of A
  always hold (1, 1) at return. Thus `Family.Leaves` holds in every pair.
* For `MemberWaiting` take the paused position at the outer launch
  itself. In the pair case each child returns in one step with the same
  record as in isolation. Replacing 1 by 1 leaves even the entire store
  equal by lookup, with the same activations and origin counts. No step
  outside the starter's subtree occurs from the outer launch through
  its join. Its sibling still has step count zero and the root waits.
  This gives `TargetsProtected` and also `OutsidePreserves` for the outer
  copy. For this binding `MemberRetained` uses `MemberStorage`. The join
  has no effects and is in turn. There is exactly one isolated position
  with the continuation frame before completion. Its copy holds 1, so the required
  `MemberPosition` cannot hold at the committed successor.

The gap is in the interface. A lawful operation at an abstract type
need not be an OP-17 row. The views and final values alone also do not
establish PAR-4's discipline on individual accesses. This example makes
no claim of an accepted source program or a change to the draft.

**The corrected premise.** In the two-start comparison of
`MemberSite.Contributions`, `Cell.copyAccess` keeps the exclusion of
the starter's target and requires the following equality for each
access to the child's copy of cell `i`. Write `p / d` for the
place with suffix `d` appended to the path of `p`. Take `d` from the path
of the access below `copyPlace (y, 0) i`, and `p` from the corresponding
entry in the cell list. For the starter's redirection `R`, require

```
R (p / d) = (R p) / d
```

The left side is the operand in order, the right side the location
represented by the copy. `CopyNamesApart` excludes an operand that names
the copy itself. `destinations` compares these two places for the child's
write. The empty suffix gives equality even when both levels accumulate
the same field. A member that does nothing with the cell owes no equality.
Checking all pairs of nested cell declarations for containment would also
constrain untouched paths. Restricting the algebra to scalar rows would
tie the proof to a particular operation inventory and leave the location
argument for marks unstated.

This belongs with the L2 dataflow and L4 locations behind
`MemberSite.Contributions`. L1 supplies the actual redirection. In
particular a PAR-4 access to the cell itself has the empty suffix.
Realization must justify the equality for any accesses used to implement
that row. The equality mentions no result of the join or execution on the
starter's stack. Its sufficiency for the entire proof remains open.

The [check with target exclusion alone](https://github.com/Ming-Research/Whitefoot/actions/runs/48999968995/job/150714095522)
failed only the assertion that the whole-pair case fails the shared
access test. `NestedField.copyAccesses` applies it to the actual events
of both completed children. The controls use the same field at both
levels, an operation with no contributions and nested addition.

**Proof boundaries.** Compare three executions, keeping their
starts distinct. The completed child's isolated execution from the
actual launch gives the first. Use the vector of current in-order
values as legal copy starts to obtain the second. The third runs on
the starter's stack. Compare the latter two only at places the child
needs, allowing earlier siblings' changes elsewhere. The equality above
addresses the change of redirection between these two executions.

**One relation for both orders.** `Family.CopyChain` relates the two
endpoints as follows. For each cell of family `f` at type
`T`, take its column of returned copies in entry order, keeping absent
copies in their slots. The empty column relates a value to itself.
For a column with first copy `copy`, relate `current` to `last` when
there exists a value `next` such that

```
Family.Leaves T f f.initialCopy current copy next
```

and the remaining column relates `next` to `last`. All four endpoints
of a link are optional held values. This uses precisely the relation
the comparison from two starts gives at a child's return.

The actual join must succeed from the available locations and values
alone. In addition, #1129 shows that for **every** such chain starting
at the target's value before reduction the joined target holds its last
value. For an operation, the identity law identifies the returned copy
with the contribution. For a mark, an absent copy keeps the previous
value and a present one installs the constant. This works even when
the target starts absent, beyond the initial `Owned` argument of
`MarkRecombines`. Distinct reached targets and fresh activation names
must preserve later targets and copies throughout `reduceCells`.

In the other direction #1163 supplies `JoinSegments` from the
two-start comparisons and the single-child replay (#1165). Each
segment runs on the starter and gives a link for each cell between
the same two boundary machines. `JoinSegments.chain` projects a
column of these links.
`memberJoinFrom_of` rewrites its initial value by `JoinOrdered.initial`
and applies `JoinReduced.endpoint` to recover the storage comparison.

This leaves separate obligations to establish availability from
`MemberWaiting`, transfer the child's steps between the two stacks, and assemble the
storage and origin comparison after all the children. They meet at a
single committed successor. The first ordinary step uses the restored
position and the source premises at that successor. A successful
join alone supplies no such premises.

### Cleanup during the replay of one child (#1130)

Does the storage comparison in `JoinReplayed.other` follow from
`MemberFacts` and the launch and entry conditions at a ready join?
Compare two runs of the same rows with a different initial value of
one cell. Let the second child end the last handle on the starter
while neither child ends it in isolation. Check whether the starter's
remaining frame can select a frozen root consumed by that cleanup,
outside the isolated footprint. A failed launch, an inadmissible
copy start, a violation of any prefix premise or another eligible
return that preserves the root would invalidate the example.

The probe uses the quantifier over lawful families, as in the field
example above. Its three values stand for 0, 1 and 2 under addition
saturating at 2. Represent 2 by a handle of the frozen object. This
tests the Lean interface. The draft's operation table does not give
that operation. Compare 0 and 1 on entry with a contribution of 1.
Check the handle count while the object lives and the validity of
stored handles separately, including after the end of life.

**An instance of the old premises.** In
[`Probe.MemberOrigins.Replay`](../../../proof/Fixtures/MemberOrigins.lean)
the root takes a one-iteration loop. Its member Y = [0] creates the
frozen value F holding 7, moves its handle into a frozen box A and
shares A. Y then starts two children P = [0,0] and Z = [0,1], each
with one handle of A. P releases its handle and returns. Z releases
its handle, reads Y's cell C through a reference, adds one and returns.
All walks are `Owned.handles`. The actual endpoint is **before** Y
joins. The question asks about that prefix without any premise on a
committed successor.

| At Z's turn or return, starting C at 1 | A handles | F value | C or Z's copy |
| --- | ---: | --- | --- |
| Actual launch | 2 | 7 | 0 |
| Actual ready join, P ran first | 0 | absent | 1 |
| Isolated Z after starting its copy at 1 | 1 | 7 | handle of F |
| Y after P, just before Z | 1 | 7 | 1 |
| Y just after Z | 0 | absent | handle of F |

The [first probe](https://github.com/Ming-Research/Whitefoot/actions/runs/49019600486/job/150777798717)
failed both assertions at input 1, preservation and stored-handle
liveness. It also failed a separate reverse-order assertion discussed
below. The [retained checks](https://github.com/Ming-Research/Whitefoot/actions/runs/49020408822/job/150780434656)
passed with the exact failed comparison and dead handle required at
1, both positive at 0, and the two reverse-order paths checked
separately. Every prefix of Y's solo run through completion passes
the live-object count check at both inputs. The checks exercise
finite machine paths. The argument for the quantifiers of
[the statement](../../../proof/Whitefoot/ConcurrencyLemmas.lean)
and [its premises](../../../proof/Whitefoot/Concurrency.lean) is as follows.

* Use `takeAll` with open orders and no exhaustion. No context starts.
  The outer loop has no external accesses. Only Z's view lists C,
  with the one identity row and its old read. Its partner lists
  nothing. Interpret only the path C, as Y's binding. The path judge
  does not separate C from itself. No other index has an accumulation.
  Both launches fit. Each program access is private to its enclosing
  taken member, including Z's copy, and the reduction accesses at
  launch reach Y's own initialized binding. Both targets and copy
  accesses meet the one-cell checks, with empty suffixes. There are
  no waits, word effects, reserved operands or nonlocal selections.
  The share reads the handle and Z has the reference in its frame.
* The root takes one step and Y takes four. P and Z take three and
  seven respectively on the displayed schedule. Each step increments
  its strand's count. No steps of other strands or longer paths can
  reach that endpoint. On every interleaving through it the counted
  handles are the ones in the store. All end-of-life steps have no
  receiver and a live object at count zero with its root and walk.
  Releasing A's root ends F's handle. Both root consumptions follow
  the corresponding end of life on that strand. Thus the releases
  of the children's bindings need program cover and those of the
  two objects do not.
* Running Y alone from its actual birth executes both children in
  order. Y consumes C in the continuation and can return even if C
  holds a dead object's handle. Each child alone from the inner
  launch returns after three steps with one A handle still present.
  These are all births. For Y there is no copy to vary. For P and
  Z the actual and reinstalled starts exhaust 0, 1 and the handle.
  `lawful` proves the algebra on this set. The same release and walk,
  points, accesses, counts, objects and non-copy values occur at
  each corresponding prefix. At return P contributes 0, Z contributes
  1, and the return check excludes the copy. Comparison through the
  identity start gives every pair in `MemberSite.Contributions`.
* Pause Y at the very same machine in both paths before the inner
  launch. Only descendants of Y step from that launch to the ready join.
  Each actual child has the control of its isolated return from the
  identity start. The extra cleanup steps change only the step count
  in that comparison of strands. The origin counts and activations
  agree. A completed child's isolated frames select no frozen object.
  The only binding differences are the other child's consumed handle
  and, for P, the other child's changed copy. The other child's own
  step witnesses failure of `OutsidePreserves` wherever such a change
  breaks agreement. This supplies the completed positions required
  by `MemberWaiting`.
* The in-order launch binds the same two fresh activations with the
  same arguments above Y's continuation. The ids, indices, counts
  and keys are the ones from the taken launch with only the choice
  changed. P's three steps expose Z's frame and leave its arguments
  and counts untouched. At this point C exists and holds the varied
  start. Z's other isolated accesses are to its handle and reference,
  equal in the two stores. This gives `JoinReplayInput`.

**The failed implication.** From this point `stepBy` on Y is a
function. Z's frame remains until the return. The next step after
the return would have Y's origin, outside Z's subtree. Thus the only
candidate drops exactly Z's activation and exposes Y's continuation.
Its target matches the varied copy and the origin counts agree.
The whole root of F is separate from C and from Z's bindings. No
isolated access even overlaps it. Yet Y's remaining frame selects F
directly through C by `SelectsHandle.selected`, which checks the
stored handle without checking liveness. So `MemberStorage` includes
the root and the first clause of `JoinReplayed.other` requires 7 to
equal absence. The second clause imposes nothing for F. The other
program write outside the copy consumes Z's own binding, excluded at
return. With initial value 0 the target holds 1 and selects no F.

**The reverse order.** In `earlierEnd` one handle stays with an outer
sibling when Y runs alone. On the actual path the sibling ends it
before Y starts the inner site. Now the first child alone releases
the frozen root and the starter retains it. The consumption is in
`InFootprint` and `objectReleaseAt` excludes it from the program-write
clause. A check of this first return must keep the second child's
frame above the continuation. The first probe expected just the
continuation.

**The correction (#1130).** Keep the full storage conclusion and
the same replay inputs. Apply two existing ownership facts to each
solo prefix of an actual member, including the starter.
`MemberFacts.soloHandles` takes each `MemberStart` at the prefix and
follows `StepsAlone` under `env.solo` from that very launch, with no
restriction on the executing frame's origin. At every machine it
requires `StoredHandlesLive`, the stored-handle liveness clause of
`MemberResources` under a name of its own, and `HandlesCountedIn`.
These facts concern one machine each. They impose no equality of
counts between executions. The concurrent realization in L14 still
owes them from EXEC-2 and ownership. The live count alone misses the
example, because the extra handle appears after F dies. The count
also has a separate use in the proof route below. The fixture checks
that `storedLive` decides `StoredHandlesLive`, so Y's solo path at
input 1 leaves `MemberFacts` unsatisfiable at every machine after its
birth, and reads both facts at an arbitrary solo prefix.

Comparing frozen roots in `JoinReplayed.other` by lifetime, as
`MemberRetained` compares member positions since #1033, would also
remove the example without the liveness half. It was not taken. The
fresh-object argument below needs the solo counts anyway, the
liveness half rests on the same ownership argument that no step
manufactures a handle, and the ordered replay (#1158), whose
`JoinPrefix` takes `JoinReplayed` as it is, would take a different
input.

This leaves the actual ownership and pending-walk requirements in
place. It avoids imposing ownership on every synthetic copy start,
which can install a value without moving it out of another place.
Restricting the cell algebra would exclude this example but would
still leave the starter's held state and stored handles to account
for during cleanup. Ignoring a selected root at return would lose
the storage comparison used after a join. Requiring equal cleanup
would lose the reverse-order execution as well as ordinary last
releases by later children.

**Proof route to check.** Extend Y's supplied birth through the
actual inner launch to the ready join to apply the new premise.
On the solo side append the in-order launch and earlier children
to the supplied path. For Z use the actual copy start as the other
start in `MemberSite.Contributions` at each varied prefix. Steps of
Z increment its step count, so equal strand records identify the
corresponding prefix of the unique actual-start solo path. Use that
path for ownership, transferring trace and object facts only where
the two-start comparison gives them.

Distinguish objects present on entry from those created in Z's
frames. For a frozen object present on entry no comparison of the
two executions' lifetimes is needed. `FrozenRootKept`, proved in
`MemberObjectPlaces.lean` from the step law, says that along any
path, under any inputs and isolated or not, from a machine at which
the object exists to one at which it has not died, its root keeps
its value. A surviving selection of a frozen value at the return
names a live object by stored-handle liveness, also through
intermediate fields, so its root on the starter is the one on entry.
On each solo path a held state keeps its holder in a paused
ancestor. The count includes that holder even between the last
explicit handle end and an end of life. A private word in
`MemberStorage` already requires liveness. The replay's position
therefore carries lifetime evidence only for objects born in Z's
subtree. `FrozenNeverChanges` [SHARE-1] is the instance of
`FrozenRootKept` with one environment and an empty first segment.

For the clause about a program write, a creation can itself be such
a write. Track the new objects' records and released values across
the two paths. On the two solo paths from actual births, a release
of an old root cannot end a handle of a new object. No such handle
exists on entry, an old frozen value or unheld state cannot acquire
one, a held state cannot end, and a word update cannot install one.
Apply the live count immediately before
and after the old root consumption. An end would decrement the new
object's count without removing a corresponding handle, even when it
decrements to zero, since the end of life is a later step. For the
varied path transfer this exclusion through the equal trace, without
assuming equality of stored walks across different starts.

Match the program releases and the cleanup of new objects while
allowing old-object steps on either side. During a stretch of pending
work order the pair (number of live objects, number of pending
releases) lexicographically. A successful end of life decreases the
first component. A release decreases the second and can queue only
ends of life. Use solo definedness to advance the starter, with no
termination assumption on user code. The count argument, the
freshness invariant and this simulation remain proof obligations.

### Comparing an enclosing record (#1131)

Can a child fill a vacant mark slot, write an ordinary field of the
same record and leave a later reader the other field? In
`NestedField.besideMark` in `proof/Fixtures/MemberSteps.lean`, compare
the whole record at three boundaries. Before the actual join only the
ordinary write should be in the record. After the join and at the
starter's in-order continuation both writes should be there. Check that
the reader can run from the inner launch and after the writer. Moving
the read onto the ordinary write should lose permission [PAR-1].
Failure at a permitted read or a difference in the final records would
rule out composing disjoint field updates this way.

The [contrary assertions](https://github.com/Ming-Research/Whitefoot/actions/runs/49020133759/job/150779525106)
failed at the conflicting permission, equal existence bits and loss
of the ordinary write. The [positive check](https://github.com/Ming-Research/Whitefoot/actions/runs/49020131139/job/150779516708)
passed. The initial record has a vacant slot, 4 and 5. At readiness
the slots contain no value, 9 and 5. Both continuations have 1, 9 and
5. The vacant slot and the first index past the end both give `none`,
but only the former exists. The permission check for a read of field 1
changes the view alone. The executable reader reads field 2.

**Proposed invariant.** Keep the same list of completed segments for
all cells. At a cut after some entries retain the remaining frames and
arguments, counts beneath each remaining origin, and the existence and
legal optional value of each reached target. For each remaining child
keep agreement with its launch at every non-copy program access of its
isolated return. The two-start comparison in `MemberSite.Contributions`
preserves the trace and object records. Changing the copy roots does
not change those other places. This lets the proof establish the access
condition before choosing the next vector of copy values.

For ordinary places use one observation at each path. Record its
existence separately. Retain an empty slot, a scalar or reference in
full, or an aggregate's heap bit, tag and number of slots. Equal
observations at every path under a place reconstruct its lookup by
induction over the value and parts. The width alone would lose the tag
and heap bit. A write strictly below the path preserves this observation
by `Owned.setAt` and `Parts.set?` in `proof/Whitefoot/Value.lean`.
The width and existence argument in the [earlier probe](https://github.com/Ming-Research/Whitefoot/blob/b48b927a47dedae2abba41b2b9c8972e0f4f6be8/proof/Whitefoot/ConcurrencyProof/MemberPlaces.lean)
is a starting point. Binding existence also needs activation membership.

At an ordinary path outside the child activations, use the agreed
target for a path at or below a reduction. Otherwise compare the
program writes covering the path, on both the actual interval and
the isolated child executions. Separation must identify at most one
child responsible for such writes. Restrict the starter's protection
to the child interval and prove protection against its siblings there
before applying the child's position. If only one execution writes,
use preservation in the other one. Without a covering write the
observation stays as it was after the launch row, including at an
ancestor of several updated fields. Drops of the child activations
are compared separately. This argument needs the real steps.
`JoinReplayed.other` alone says nothing about an ancestor's tag after
a field write. A proof must track writes on the replay path, mapping
copy suffixes by `Cell.copyAccess`, and account separately for object
cleanup. The finite example does not prove that frame property.

### A handle selected after an inner join (#1131)

Does protecting a frozen object's value from steps outside the starter
suffice for the storage comparison in `JoinOrdered.control`? The frozen
case of `MemberStorage` follows a handle from any frame, including through
a reference whose target the frame never reads. `OutsidePreserves` tests
the place being compared. The binding that holds the handle and the
object's value are different places [EXEC-2].

Compare two schedules of `JoinHandle.script` in
`proof/Fixtures/MemberOrigins.lean`. The starter gives one handle to its
only child. The starter and an outer sibling have references to the
binding holding the other handle. Only the sibling uses its reference.
In one schedule it ends that handle between the inner launch and the
child's release. In the control it takes no step. Run the child alone
from the inner launch and the starter alone from the outer launch.

Reject the proposed comparison if the child cleans up the object, the
starter alone still selects its value at the continuation and the outer
sibling changed only the handle binding. A missing launch, a stuck step,
a failed premise or a difference in the control would invalidate this
witness. Check the finite runs separately from the argument about all
paths to the same machine and the quantifiers of the shared statements.

**Machine evidence.** In the [first check](https://github.com/Ming-Research/Whitefoot/actions/runs/49019203906/job/150776523607)
only the assertion of equal frozen lookups after the sibling's release
failed. The [second check](https://github.com/Ming-Research/Whitefoot/actions/runs/49019208055/job/150776537355)
required `some false` there and passed. Neither a failed step nor a
missing continuation counts as a difference. The guard checks the frame,
point, return to running mode, empty queue and removal of the child
activation. The Lean example derives the old `MemberStorage` selection
from the reference and handle present in the isolated store.

| At the inner continuation | Binding b | Frozen value |
| --- | --- | --- |
| Actual, sibling has not stepped | handle | 3 |
| Actual, sibling ended b first | empty | empty |
| Starter alone from its own launch | handle | 3 |

**Argument about the statement at the time of the check.** The
following is an analysis of the premises, not a Lean proof of their
universal quantifiers. Take the outer launch itself as the starter's
birth, pause and isolated position. The starter [0] moves h into
[0,0] at the inner launch. After that launch [1] reads its own
reference, queues the release of b and ends that handle. The child
queues the release of h, ends the last handle, ends the object's life,
releases its value and returns. Stop before [0] joins.

* The outer run has two entries and the inner loop one. The only
  non-private program access of a member is [1]'s consumption of b.
  Use the single denotation in `JoinHandle.sites`. No pair needs a
  disjointness proof. The release of the value is the child's
  `objectReleaseAt` event. Both cell lists are empty, so each
  `CopyStarts` store is the launch store and `Contributions` compares
  each execution to itself. No row uses a reserved name, waits, starts
  a context or accesses a word. The handle count follows creation,
  share, two moves and the two ends. All walks are `Owned.handles`.
* The trace fixes both launches and the order of the ends. In
  particular [1]'s read follows the inner start event. Reordering a
  step without an event cannot change the sources of either handle.
  The isolated runs of each outer member and of the child return.
  The child alone still has b in the store. At its completed position
  the difference at b is unprotected because of [1]'s step. The
  child's frames are empty, so the old frozen selection imposes no
  comparison. The child's own binding is empty on both sides and the
  activations still exist. The release and return change no origin
  counts. This gives the child comparison needed at the ready join.
* In isolation [0] launches one frame, queues the release, releases h
  and returns from the frame. The remaining handle prevents cleanup.
  The one-child replay here preserves the frozen value, agrees with
  the child's isolated execution outside the dropped activation and
  needs no copy links. The actual join drops that activation too. The
  only isolated position matching the resumed frame is immediately
  after the child's return. Earlier positions still have the child
  frame and the next return completes [0].
* On **every** path between this birth and the joined machine, the
  outer root waits for [0] and [1] can only queue the release of b,
  end its handle or return. The recorded handle ends and the child's
  end of life exclude [1] ending the last handle. Thus every step
  outside [0] preserves the frozen root, including all its subpaths.
  In the isolated store [0]'s unused reference still selects b and
  hence the object. The old comparison demands equality at the root
  itself, contradicted by the table.

This is a counterexample to the requested **endpoint** and to restoring
the old position at this join. The actual step fixes the successor by
`MemberStepResult.preserved` and `MemberResume` must work at this birth.
`MemberJoinOrder` takes a universal theorem about replay on all code as
an implication premise. Exhibiting the replay here does not prove that
premise or formally negate the implication. The example exhibits no
program read of a dead object and no defect in [PAR-1] or [EXEC-2].
Section 7 records the Lean proof of these premises and of the
contradiction to the old statement (`old_fails`).

**Proposed comparison.** Keep a protected frozen value comparable
while neither machine records that object's life as ended. Test
`(m.obj? o).map Obj.live ≠ some false` on each side. Absence of a
record is distinct from a recorded death, which matters at creation.
Keep this condition even across temporarily inaccessible frames. A
child can create a frozen value and hand on its handle before returning.
Keep the selection test for prospective accesses. In particular, for
an actual program read, the earlier handle reads in `HandleSources`
must establish actual liveness using agreement and `MemberResources`,
and the isolated read requires `liveRoot`. The cases `coverReads`,
`byHandle` and `fresh` in `ConcurrencyProof/MemberObjectPlaces.lean`
already use the corresponding liveness or absence facts. This is the
same distinction needed by the ordinary transfer. It belongs in one
comparison shared by positions and join results. Requiring just
successor resource facts cannot exclude the table, since both remaining
handle counts are correct in their respective executions.

### The active rule at the time of the investigation

The active specification reads the same way (read on 2026-12-07, not run).
Its PAR-1 permits two adjacent statements by their paths alone and then says
"every partial operation in the window has already been discharged by its
owning static Goal"; its HOST-1 lets an overlapped statement run "while an
earlier independent statement has not completed or never completes". With two
calls, `call check(n); call use(A, n);`, where `use` requires `n < 10` and
that requirement is proved from `check`'s postcondition, the second call
would run with its requirement false.

Item 839 ran the witness on the active checker before amending it. The
permission tests it added are in `compiler/src/semantic/tests/permission.rs`;
two runs it made and then deleted are recorded here.

- `check(n)` ensures `result == n` and `result < 10` and spins otherwise, and
  `read_at(v, n)` requires `n < v^.len` for a `v` of ten elements. The checker
  permitted `(check, read_at)` and `(check, let y = v^[n])` as eligible pairs
  (fast run 48045245805, commit e3b8e2a84), and `runs` held `check` with
  `read_at` (run 48050281945, commit 3bdc5b426).
- A program test built that pair with every offer taken (`--par
  --par-call-grain off`) and `n` at least 2^40 - 1: at two and four workers the
  process ended with SIGSEGV while `check` should spin, and under the `--par`
  default it kept spinning only because the call grain did not offer the call
  (run 48046179945, commit deb26f45a).
- A probe walked the retained derivation of `read_at`'s requirement: its
  `CallGoal` root reaches a node whose event is the `S13` at `check`'s call,
  a node inside the first member (run 48047385698, commit 55c69d513). This is
  the record the amended permission reads.
- The loop form, `i <= n + 1` as a header invariant that holds at iteration j
  because `guard_at` returned at j - 1, was `PermittedEligible` (run
  48047135988, commit 576ce8181).

The gap and `coverGap` are one fact seen twice: a premise or a proof that
holds of a member only after the members before it returned says nothing of
that member when the site is taken. `CoveredIn` (section 3) is therefore a
premise part L14 can give of a late member only under the corrected rule.

## 5. Each statement

"Rests on" names statements of other parts by their names in
`proof/Whitefoot/theorems.txt`, which records their proof status. Sizes are
Lean lines, estimated from `StepShape.lean` (103 lines for one case split over the step
function) and `Determinism.lean`; they are guesses. "As written" is the
statement before block A's correction; section 1 gives each correction.

| Statement | As written | Route | Rests on | Size |
| --- | --- | --- | --- | --- |
| `AccumulationAnyTree` | true; restated over the carrier | a tree's value is the fold of its leaves; a fold is invariant under `Perm` by associativity and commutativity | nothing | 120 |
| `CertificateGivesDisjointness` | true | `firstOverlapping = none` gives `pairOk` of every pair; `SeparationSound` | nothing | 80 |
| `NoLinearSelfHandle` | true | induction on `HoldsHandle` gives an owned part of `ty o` that is a handle to `ty h` (`TypeTable.Closed` for the step); `shareTypes` refuses it at `h = o` | nothing | 120 |
| `GuardHoldsAtEffect` | true | the events of each step (frame lemmas); only the point of `atomicStep` emits `atomicEffect`; invariant `seen.length ≤ h.words.length` | proved (#828) from nothing | 250; one walk over the step (`Guards.strandLog`) serves both rows and is about 890 |
| `GuardChangesOnlyByWrites` | false (`guardClaimed`, `guardPart`) | frame lemmas: another strand's step leaves this strand, the store at the test's reads and the words' claim counts; a binding the test reads outlasts the wait (`FrameReach.kept`) | proved (#828) from its own premises, `RowsStayLocalIn` among them; it takes no other open statement | 400; about 180 in `Guards.lean` and 3,054 in `FrameReach.lean` |
| `ReadOnlyNeverWrites` | false (`readOnlyRelease`) | every write of a step is admitted under `Strand.writes`, the creation's and the end of life's roots apart; held objects exist; fresh identities | `ReachableWellFormed` | 400 |
| `FrozenNeverChanges` | true; proved (#1130) | the instance of `FrozenRootKept`, which `MemberObjectPlaces.lean` proves from its step law: a strand's step changes a frozen root only by the object's death, a creation of an absent object or a claim of a word, and a host step keeps it | nothing | 50, as written |
| `AtomicExclusive` | true | invariant: a member that has not completed has a starter that is joining it and whose reach it copied; a holder's id prefixes its members' | `ReachableWellFormed` | 500 |
| `StartedStrandIsolated` | false (`foreignBinding`) | the reference invariant of section 3, which the walk of an ordinary run carries (`Ordinary.logged`) | proved (#830) from its own premises, `StartArgsAreValues` and `RowsStayLocalIn` | 700; the walk was there, and the theorem is about 25 |
| `PermissionSeparates` | false (`coverGap`, `ownGap`, `copyListed`) | For program accesses, separate own storage by origin, own from non-private storage by the concrete root check, and view places by `SeparationSound`, `PositionReadsApart` and permission. Accumulating accesses reach private copies. The object release in `frozenMembers` needs the order argument in the next row. | proved (#830) from its own premises, `CopiesUnnamedIn` among them; it takes no open statement | 700; about 1,200 in `LaunchAccesses.lean` and `StepEvents.lean` |
| `ChapterTwelveRaceFree` | false (the same, `foreignBinding`, handles, `wordWitness`, `wordContext`) | By four statements of one step, two of which rest on three more ([section 7](#the-three-parts-of-race-freedom)). Bindings use isolation, `PermissionSeparates` and the start and join orders. States use `AtomicExclusive` and the order from completion to the next point. For frozen values and words use handle sources, counts and the order from each handle end to the end of life. Word reads and claims also have the shared order and the PAR-1 boundary check. | `HappensBeforeStrict` (proved), `ReachableWellFormed`, L4's two premises | 130 for the composition; about 3,700 for #1931 with its fixtures; the rest a guess: 1,700 to 2,500 for #1949 and #1950, and #1932 |
| `PermissionKeepsInOrder` | (a) false (`markRelease`, `copyWrite`, `frozenTarget`), (b) false (`hostBetween`, `shortOrder`, `terminatedLocal`, `copyRead`, `copyWrite`, `nestedRelease`, `cutBeforeJoin`) | section 6 | `ReachableWellFormed`; the commuting lemma, which `StepsCommute` also needs | 5,000 with the two below |
| `HostEffectsFollowSharedState` | false (`shortOrder`, `terminatedHosts`, `divergentCell`) | the same simulation, on every prefix | the same | |
| `NonCompletingIteration` | false (`laterMemberState`, `twoStuckSites`, `memberEnds`, `terminatedHosts`, `divergentCell`, `hostAfter`) | the same simulation, at a final execution | the same | |

`AccumulationRecombines` and `MarkRecombines` are proved; their statements
change with the carrier.

## 6. The simulation statements

The three statements compare an execution of a permitted choice with one
that overlaps nothing. The difference between the two machines is at a taken
site: the members are strands with copies of the listed cells, where in
order they are frames on the starter's strand that access the cells
themselves. Origins, counts, activation and object identities are the same
by construction (`Frame.origin`). The proof has three pieces.

1. **Serial.** An execution of the taken choice in which, at every taken
   site, a member takes its first step only after the member before it
   completed, and an execution that overlaps nothing, simulate each other
   step by step. The comparison removes one level of nesting at a time
   ([below](#one-level-of-nesting-at-a-time)). It needs the premises of every
   choice between the two (`ChoiceFaithful`, section 3): `CellsAccumulate`
   speaks of members that return, and in direction (b) one may not.
2. **Reordering, to a serial execution and then the late steps.** An
   execution of the taken choice whose trace is covered and has no race is
   rearranged, by exchanging adjacent steps that do not depend on each
   other, into a serial execution followed by steps only of origins after a
   member that has not completed (`AfterIncomplete`, read at the
   execution's last machine): the late steps. `PermissionSeparates`
   separates program accesses. `StepLabel.Independent` still tests all
   accesses, including object releases, and the dependencies between
   handle ends, starts, joins and other effects. An ordered conflict
   with cleanup cannot be exchanged on the strength of race freedom.
3. **Late steps.** The late steps change nothing the three conclusions
   compare: they do not end the execution, they add to the history only
   host events of late origins, and they change the state of no object that
   no strand holds, that no late origin created and none of whose handles a
   late origin ended. Proved from the frame lemmas, the cover and the
   invariants.

This note first gave two halves, the second saying that a taken execution is
reordered into a serial one that holds the same state. That is false where a
member does not complete: in the fixture `stuckMember` the first
member is stuck and the second writes its part
(`proof/Fixtures/Concurrency.lean`, the guards after it), and no serial
execution holds that write, the second member taking no step in one. Reading
"serial" as "each member's steps together" instead moves the fault into the
first piece, since in order the second member never executes. With every
member complete there is no late step, so direction (b) of
`PermissionKeepsInOrder` is pieces 1 and 2; `HostEffectsFollowSharedState`
and `NonCompletingIteration` take `late` to be the host events of the late
steps, and piece 3 gives their other clauses. `memberEnds` and `lateRelease`
(section 1) are the instances for piece 3's first and third clause;
`HandlesFaithful` now excludes `lateRelease`, whose later member ends a handle
of a shared object it was given. `ChoiceFaithful` excludes `lateRelease` and
`stuckMember`, since a member of each is stuck. A member that loops, or that
waits for a turn that never comes, does not complete either, and the premises
admit it.

**As the library states them.** `ConcurrencyLemmas.lean` states the pieces as
`SerialMatchesInOrder` (piece 1, directions (a) and (b)),
`TakenReordersToSerial` (piece 2) and `LateStepsLeave` (piece 3). They share
two structures. `TakenFaithful` holds the premises of the three simulation
statements (`ChoiceFaithful`, `HandlesFaithful` and that the orders cover the
execution, which the host did not terminate) together with the race freedom `ChapterTwelveRaceFree`
gives of them; pieces 2 and 3 take it, and piece 1, which speaks of no one
taken execution, takes `ChoiceFaithful`. `Rearranged c env env' m m₁ m₂` is
what piece 2 gives and piece 3 takes; piece 1 (b) is applied to its serial
execution, which reaches `m₁`. In it `env'` keeps `env`'s choice and reorders only taken members'
places in the orders (`MemberReordering`); a serial execution under `env'`,
each step of an origin that is not `AfterIncomplete` at the machine it is
taken from (`SerialReaches`), reaches `m₁`; late steps, each of an origin
`AfterIncomplete` at `m`, lead to `m₂`, or, where another strand ended the
execution, come before the step that ends it, which `m₁` has without them
(`LateAside`); `m₂` ends as `m` does with the same shared states and the same
objects held, and where no strand of `m` owes a step holds what `m` holds
(`Machine.Matches`: the end, the store, the members, which strands completed,
whether every taken site is past its join and which objects a statement
holds); and `m`'s history comes to `m₂`'s as `HostOrderAdmits` allows. Piece 2 also gives, where `m` is final
and ended or leaves no strand owing a step, that after the serial part no strand that is not late has a step
(`NoSerialStep`), from which piece 1 (b) gives a final execution that
overlaps nothing. `ConcurrencyProof/Observables.lean` proves the three
simulation statements from the pieces and `ChapterTwelveRaceFree`
(`permissionKeepsInOrder_of`, `hostEffectsFollowSharedState_of`,
`nonCompletingIteration_of`): where every member completed no origin is late,
so the late steps are none (`LateReaches.eq_of_none`); otherwise piece 3's
`late` host events, merged into the in-order history (`Merge.along`), are the
statements' `late`. The fixtures decide each piece and the three statements
at every final of the accurate scripts under orders that name the effects
(`piecesHold`, `proof/Fixtures/ConcurrencyLemmas.lean`). The conclusions hold
also of `stuckMember` and `lateBesideState`, which meet every premise but that
no strand is stuck (`piecesHoldStuck`), and of `lateRelease`
(`piecesConclude`), which fails `HandlesFaithful` too.

**The exchange.** Under one environment two steps that each make an effect
the inputs order are never both in turn, and `Machine.Same` holds the two
external histories equal, so the exchange of two members' host effects is
neither a pair of steps of one environment nor an equality of
`Machine.Same`. The exchange lemma is therefore stated under the environment
with every order open (`Env.unordered`; an order with no entry left gives
every strand its turn, `namesNext`), with an equivalence that holds the same
state and each strand's events, and says nothing of the order of the events
of different strands. It has two forms: two steps of
different strands that do not depend on each other, both allowed at one
machine, reach equivalent machines in either order; and the second of two
such steps taken one after the other is allowed before the first, to an
equivalent machine. Two more statements go with it: steps respect that
equivalence, as `SameRespectsSteps` says of `Machine.Same`; and the converse
of part L1's `OpenOrdersAllowEveryStep`, that an execution with every order
open is one under the inputs whose orders begin with its ordered effects as
it made them, whatever entries follow. The reordered environment of
`MemberReordering` is read from it: its orders are those effects in the
serial order, followed by the entries of the given environment's orders that
the execution did not use, which `OrdersCover` makes a tail and not a
shortfall.

The library names them `StepsExchangeDiamond` (the first form),
`StepsExchange` (the second, which the rearrangement uses), `AlikeRespectsSteps`
and `OrdersReadBack` (`Env.readBack`). A step's label (`StepLabel`) is its
source, its events, what a guard's test read (`guard`) and the activations the
step began, ended, left, dropped or joined (`acts`); two labels are
independent (`StepLabel.Independent`) when their sources concern different
strands (`StepSource.concerns`), no
two of their accesses overlap with a write or consumption, neither starts or
joins the other's strand or ends the execution, they name no object both
unless each only adds a handle, neither changes what the other's guard read or
names a binding of an activation in the other's `acts`, and neither begins a new
lifetime of a binding whose scope the other ends, no guard read a binding
of an activation in the other's `acts`, and where one claims a word the other
accesses no part of it (section 3). The equivalence is `Machine.Alike`: the same value at each
root, the same activations, bindings out of scope, objects, walks, strands, counts and members, the
same end and counts of ordered effects, and each strand's events alike
(`EventsAlike`: the same events, the roots a scope's end names in any order,
since the order a store lists an activation's roots follows the order they
were written). It relates the histories strand by strand; the order of host
events across strands is the order of the labels, which the rearrangement
changes only by `Swaps` of adjacent independent labels. Block M2b shows that
the serial order needs only exchanges that move a taken member's step past an
adjacent step outside that member, which `HostOrderAdmits` allows when their
accesses do not conflict (inferred, no proof written).

The statements ask of a machine that an execution with every order open
reaches it, and not that the code is safe (`Good`): nothing in the exchange
reads the code's other executions. `Fixtures/ExchangeUnsafe.lean` decides
them at every state of eight scripts that have an execution with a stuck
strand or a race. Six of the eight have independent steps. `stuckMember` and
`lateRelease` have none, so they are no evidence for the exchange. These are
enumerations within a bound; the proof below reads no other execution either.

The first form also asks that the host's termination has come at none of the
places of the order of host effects that the two steps together take. Each
step alone takes the first of those places; after the first of two host
effects the host may have terminated, and the second is then not allowed
[HOST-2]. The labels do not show it, since a step's events do not say at which
count of host effects it was taken (`oneHostEffect` is the witness, and
`twoHostEffects` has a pair the premise admits). The second form needs no such
premise: both steps were taken, one after the other.

The proof of one square of steps is `StepSquare.commute`
(`ConcurrencyProof/StepSquare.lean`): of two independent steps of one reached
machine that each read alike after the other (`ReadsAgree`), from
`FrameRepeats` and `EventsStayWithTheirStrand`, both taken as premises and both
proved (`ConcurrencyProof/FrameRepeated.lean`, `DeterminismSteps.lean`), which
gives `stepsExchange` and `stepsExchangeDiamond`. It rests on four facts of the
machine:

- No two strands of a reached machine run in one origin
  (`StrandOrigins.originsApart`), so two steps of different strands raise the
  counts of different origins and begin different activations and strands.
- The activation of every frame exists (`FrameActivationsExist`), and each
  activation a step's counts number exists after it or is one the step
  compares (`StepActs.born_compared`). So a step taken alike from two machines
  compares the same activations (`StepActs.stepActs_same`).
- A step adds to each of `shared`, `hostDone` and `ends` the number of its
  events of that kind (`StepCountsFromEvents`), so `FrameRepeats` needs no
  conclusion on them.
- What a step shows at a place none of its events writes stays, its shape
  included (`PlaceFrame.Progress.observes`). Two values of one root with one
  shape at every place are equal (`PlaceFrame.lookup_of_shapes`). So the value
  of an array of which each step writes one element follows from the values
  `FrameRepeats` gives under each written place, and needs no other
  conclusion.

That each of two independent steps reads alike after the other is
`IndependentReads.independentReads` (#832). It has two premises: the first
machine is reached, and at each place in the order of host effects that the
step takes, the host's termination has come at both machines or at neither.
The first form has the second premise from its own on the host's termination,
and the second form from both steps having been taken (`hostOpen`, below). The
theorem compares the machines before and after one step, and
the other may be taken from either. So it serves both forms: for the second,
the later step is compared from the machine after the first step back to the
machine before it, `FrameRepeats` then takes it there, and the first form
closes the square. Most fields of `ReadsAgree` follow from what a step's
events change (`FrameWrites`, `FrameRecords`, `FrameFromEvents`). The events
do not show the rest, which are facts of a reached machine:

- No strand is to be joined by two strands (`StepKeeps.kidsApart`), so two
  steps compare no activation both (`IndependentReads.actsApart`), and a strand
  one step joins has no record the other changes. A child keeps where its
  result goes (`StepKeeps.resultKept`).
- Whether a strand holds an object changes only in a step with the event of a
  statement that takes effect or completes (`StepKeeps.holders`), and the words
  a guard has read are of objects that exist (`StepKeeps.readExists`).
- A step after which the execution has ended has an event that ends it
  (`StepKeeps.endingEvent`), and a join has the event of each strand it joins
  (`StepKeeps.joinEvents`).
- A step reads no part of a word that holds nothing where it starts
  (`WordAccess.accesses`), so a step that creates a word is dependent on each
  step that accesses it.
- The host's termination has not come at the place a step's host effect takes
  (`IndependentReads.hostOpen`), which gives the second form that premise
  without one of its own.

`OrdersReadBack` is proved apart from these (`StepOrders.readsBack`), with no
premise: a step takes its turn for exactly the ordered effects its events
name, an end of an object's handle among them, each in the origin of its event.
So the orders read from the trace give every step its turn.

`StepsCommute` does not follow from the first form alone, since two steps the
inputs both allow may use one object, one of them ending a handle of it, and
so not be independent. Its proof shows of two steps of different strands, both allowed
under one environment whose orders cover the machine, the weaker
`DrainedLabel.MayExchange`: accesses of the two that conflict would be a race,
which `SafeRuns` excludes, and of any two of their events that use one object
one only adds or ends a handle of it. A guard's evaluation that tests false and reads its
words again makes no ordered effect, so the inputs would allow it beside
another strand's claim, on which it depends; the premise that no guard names a
one-word cell (`GuardsNameNoWord`) excludes it. The histories `Machine.Same`
adds to `Machine.Alike` are equal because at most one of the two steps takes a
host effect under covering orders. `LEAN-L12/779.md` says how it is proved.

**The rearrangement apart from the machine.** `proof/Whitefoot/Confluence.lean`
proves determinism from a diamond over a step function, a path and an
equivalence, and knows nothing of the machine; `Determinism.lean`
instantiates it (`commuting`). The rearrangement is an argument of the same
kind: where the second of two adjacent steps of independent labels may be
taken first, to an equivalent state, and steps respect the equivalence, a
path is rearranged into any order reached by exchanging adjacent independent
labels, to an equivalent state. Block A proves it beside `Confluence.lean`
and states the machine's exchange lemma as what instantiates it. It names no
control, so it does not wait for part L6's model, and the exchange lemma's
form is then fixed by a proof that uses it. Block M2b instantiates it and
shows that every exchange the serial order needs is of steps that do not
depend on each other.

Since part L4's merge the trace also records reference bindings
(`refBind`) and scope ends (`scopeEnd`), and the two choices differ in them:
in order a member's bindings leave scope at its return, in an event of the
member's origin; taken, they leave at the join, in an event of the starter's
strand that also names the member's copies of the listed cells
(`activationEnd` at the join of `stepStrand`). The statements compare
histories, which hold host events only, and are not affected; the serial
piece compares the two traces by their accesses and host events, not by
every event.

**Cleanup that moves between strands.** The ends of two handles of one object
by two strands do not exchange as steps: the strand that ends the last one
owes the end of life. Part L1 met this
(`research/investigations/l1-determinism/README.md`, question 5), and a guard
of `proof/Fixtures/ConcurrencyLemmas.lean` shows on `frozenLastHandle` that the
two orders reach machines that are not `Machine.Alike`. Block A
kept the relative order of the ends of each object's handles:
`StepLabel.Independent` makes two steps that use one object dependent unless
each only adds a handle. The serial order cannot be reached that way: where the second member ends its handle first, its
end must come after the first member's (`flatRelease`,
`serialByExchanges onlyIndependent`), and where the object holds a handle of
another, no order that keeps the origins gives the in-order execution
(`nestedRelease`, section 1). So `MemberReordering` leaves the order of the ends
of a frozen or one-word object's handles free and keeps a shared object's, and
`proof/Whitefoot/CleanupTransfers.lean` states how the steps themselves move.
`Machine.drain` does all owed cleanup of frozen and one-word objects,
wherever it stands in a strand's queue; the cleanup of a shared object, the
release of a binding and the drop of an activation stay the strand's own
steps. `Machine.AlikeButCleanup` is `Machine.Alike` but for which strand made
the events of such a cleanup, where they stand among a strand's events, and the
strands' counts of steps. `drainedStep` is a step followed by a drain, with
the step's own label. `CleanupTransfers` is six local statements:

1. `CleanupExpands`: a drained step is answered by steps of the machine, the
   stepping strand's owed cleanup and then the step.
2. `CleanupFinishes`: where the drained form owes nothing, cleanup steps reach
   it.
3. `CleanupProjects`: a cleanup step leaves the drained form as it was, and any
   other step is a drained step.
4. `DrainedStepsRespect`: drained steps respect `Machine.AlikeButCleanup`.
5. `DrainedStepsExchange`: two adjacent drained steps exchange where
   `DrainedLabel.MayExchange` holds.
6. `DrainedStepsPass`: a drained step that another may pass
   (`DrainedLabel.MayPass`) stays available before and after it, whether the
   two follow each other or both start at one machine.

The statements are of machines that are `Machine.Distinct` (section 1). Every
reached machine is (`distinct_of_reaches`), and so is its drained form
(`drain_distinct`), both proved.

A drained step may end the execution: `MayPass` is `MayExchange` but for that
end, so such a step is moved before others and nothing after it. The host's
termination is no drained step. The host may terminate after a host effect and
not before it, so it does not stay available (`waitsForHost` under a
termination), and the pieces are of executions the host has not terminated
(`TakenFaithful`). For two steps of one machine `DrainedStepsPass` also asks
that they leave a handle of each shared object whose handles both end
(`Machine.LeavesShared`): neither end is the last where both may be taken, and
the one taken second would be (`closesSee`).

`drainedExchanges_of` proves from them the hypotheses of
`Confluence.Exchanges`, so the rearrangement proved apart from the machine
applies to drained steps.

`MayExchange` differs from `StepLabel.Independent` in steps that use one
object. They exchange where one of any two of their events that use it only
adds or ends a handle, unless one of the steps ended the last handle of a
shared object. Ends alone are not enough: two members may each take a further
handle of a shared object and end it, and between them a context may close
another handle or take effect in a statement on it. Those steps have to pass
the members' shares too (`sharesInside`, `sharesBesideStatement`, the guards
on `onlyEnds`). The rest of `MayExchange` is `StepLabel.Independent`'s: its
conditions on guards, activations and scopes (`StepLabel.Spares`), and the one
that refuses a claim of a word beside any access of a part of that word, whose
count of claims a guard's read records (`wordParts`; `claimsOtherPart` shows
drained steps need it). A drained label shows no cleanup, so a
read that nothing orders before the release of a frozen root is independent of
the last end by its label, and the two do not exchange (`racyRead`). The
premises exclude such a read twice: no execution in any order of effects has a
race, and a read of a frozen root follows one of a live handle
(`RowsStayLocalIn`). `racyRead` fails both. No script yet shows that the
exchange needs the absence of races beside the other premises.

`proof/Fixtures/DrainedSteps.lean` decides the six statements at every state
that has not ended of every execution of the scripts that meet
`CleanupPremises`, one state of each class of `Machine.Alike`: an outside
context that ends a handle of the members' object in each place of the order,
flat and nested (`besideFlat`, `besideNested`), one that the end of the
execution cuts short (`cutBeside`), members that take a further handle of a
shared object (`sharesInside`, `sharesInsideStuck`, `sharesBesideStatement`)
and a queue that holds a shared object's cleanup before a frozen one's
(`sharedFirst`), whose drained form no execution reaches.
`DrainedStepsMore.lean` adds the other steps that may owe a cleanup, and a taken
site inside a member of a taken site, whose members release handles of one
object at both levels (`nestedSiteReleases`). `DrainedSteps.lean` also
decides whether the exchanges bring every execution of a script, wherever it
is cut short, to the serial order (`serialByExchanges`): they do for every
script that meets the premises, and do not for `closesSee` and `nestedStuck`.

**The parts of `CleanupTransfers`.** Its proof has four parts, and
`cleanupTransfers_of` (`ConcurrencyProof/CleanupMachines.lean`) proves the whole
from their statements: `CleanupsSettle`, `StepBesideCleanup`,
`DrainedStepsRespect`, and `DrainedStepsExchange` with `DrainedStepsPass`. The
first two give `CleanupProjects`, and with the third `CleanupExpands`; the
first alone gives `CleanupFinishes`. `CleanupProjects` applies them to a
machine and its drained form. The other two first run the cleanups owed next,
and go by induction over those (`cleanupReaches_drain`).
`CleanupsSettle` is proved, and `CleanupFinishes`, which needs no other part,
with it (`ConcurrencyProof/CleanupSettle.lean`). `StepBesideCleanup` is proved
too, and with it `CleanupProjects` (`ConcurrencyProof/CleanupThenStep.lean`,
described in `LEAN-L12/1962.md`). `DrainedStepsRespect`, and from it
`DrainedStepsExchange`, `DrainedStepsPass`, `CleanupExpands` and
`CleanupTransfers` itself, are proved in `ConcurrencyProof/EquivalentSteps.lean`
(`LEAN-L12/1963.md`).

The machines in between need not be reached (`sharedFirst`), nor need those a
step makes of them. So `StepBesideCleanup` speaks of a reached machine and of
any machine cleaned from it, and `CleanupsSettle` of `Machine.Cleanable`
machines: distinct, each live object counting at least the handles of it the
store holds, `CleanupPremises` holding of the objects, each owed cleanup
standing in its queue as the strand's own steps leave it, the trace recorded,
and no event of a strand naming the end of a life that has not ended.
`CleanupsSettle` says that cleanups keep a machine `Cleanable`, end, and come
to equivalent drained forms from equivalent machines. It says so of every
`Cleanable` machine, so the condition has to hold all that cleanups rely on:
without either of its two facts of the trace, a machine that no execution makes
is a counterexample (guards of `proof/Fixtures/CleanupMachines.lean`).

Its proof (`ConcurrencyProof/CleanupOrder.lean`) reads a machine as a view of
its cleanups: what each root holds, each object, and what is owed of each
object, without the strand that owes it. A step of a cleanup is a step of the
view, named by its object. Two of different objects exchange to the same view,
also where both end a handle of one inner object, since which of the two ends
is the last does not show there; so all orders end alike
(`Confluence.finalsAgree`). `Machine.SameButOwners.drained` states this of
machines: two `Cleanable` ones that differ only in which strand owes each
cleanup, and which did those that are done, have equivalent drained forms. It
takes no unproved premise. That a reached machine is `Cleanable`
(`ConcurrencyProof/CleanupReached.lean`) takes two new facts of a step: it
leaves a release of a frozen or one-word object's root owed only right after
the object's end of life, and a strand it completes owes nothing.

`StepBesideCleanup` says that a step is taken before the cleanups of any
objects exactly when it is taken after them, to machines whose drained forms
are equivalent. The machines themselves need not be: where a cleanup and the
step end the two handles of an inner object, the order decides which strand
owes that object's cleanup (`ownerDiffers`).

An object's end of life and the release of its root are one unit there
(`Machine.cleanObject`). `Machine.drain` recognizes a cleanup by the two events
standing beside each other in the strand's trace, and a drain between them
would let the strand's own step part them (a guard on `sharedFirst`).

The proofs of the exchange also use `StepsIgnoreHandleCounts`, of a step where
objects have other handle counts (`LEAN-L12/1964.md`).

`proof/Fixtures/CleanupMachines.lean` decides these two statements at the
machines cleaned from a script's states in every order. It decides the first
also one step after them, and at the `Cleanable` ones among the machines that
one change of the trace, an object or a queue makes of them.

**The premises on handles.** `HandleFacts` holds three facts of a machine, and
`HandlesFaithful` asks them of every execution that takes no more sites, as
`ChoiceFaithful` asks the members' premises and that no strand is stuck. Pieces 2 and 3 take it through
`TakenFaithful`, and so do the three simulation statements; piece 1 compares a
serial execution with one that overlaps nothing and does not take it.

`MembersEndNoOutsideShared` says that a
taken member is handed no value that holds a handle of a shared object, and
writes or consumes no place outside its own storage that holds one. A member
that takes a further handle through a reference may end it, since the handle
it was taken from outlives the member. It is false of `closesSee`,
`nestedStuck` and `lateRelease`. `FrozenHoldsNoShared` says that no value in a
frozen or one-word object holds such a handle [SHARE-1, TYPE-12]; without it a
cleanup that moved could end a shared object's last handle. The third field,
`owed`, is `CleanupOwned`: every stored handle names a live object, each live
frozen or one-word object has a value and a walk that lists the value's handles,
and each such cleanup a strand owes releases what its walk lists
(`MemberResources`), wherever it stands in the queue. `MemberFacts` says this of
the next step of a member only. An outside context may end the last handle too
(`besideFlat`), and a cleanup may stand behind another that is not defined: a
drain does it although no execution does, and with a walk that lists another
object's handle it ends that one (`buriedCleanup`, which the review of #834
found).

`cleanupPremises_of` (`ConcurrencyProof/Reorder.lean`) proves that what the
pieces take gives everything `CleanupTransfers` takes, for every order of the
effects. Each premise is to come from:

| Premise of `CleanupPremises` | Taken from | What is to give that |
| --- | --- | --- |
| No race in any order of effects | `ChoiceFaithful` | `ChapterTwelveRaceFree`: #831 fixes the statements its proof shares, #1930, #1931, #1932, #1949 and #1950 (delivery #1929) prove them, and #822 joins them |
| Handles counted | `ChoiceFaithful` | `countHandles` of part L4 (#1798), proved |
| Steps name places of their frame | `ChoiceFaithful` | `RowsStayLocalIn` from part L4 (#1921) |
| No shared handle in a frozen or one-word object | `HandleFacts.frozen` | [SHARE-1, TYPE-12]: `frozenHandlesFollow` (#1933), proved from the premises in [`LEAN-L12/1933.md`](LEAN-L12/1933.md) |
| Each cleanup of a frozen or one-word object ends the handles its value holds (`CleanupOwned`); with the counts, an owed cleanup step is defined (`CleanupPremises.defined`) | `HandleFacts.owed` | the release walk of the object's type [STOR-3], for every such object and every strand: `cleanupHandlesFollow` (#1933), proved from the premises in [`LEAN-L12/1933.md`](LEAN-L12/1933.md) |

`MembersEndNoOutsideShared` is no part of `CleanupPremises`: the exchange holds
without it, and it is what makes the exchanges reach the serial order. It comes
from [PAR-1], whose permission refuses a member that writes a place where a
handle of a shared object is stored (`Judges.writesHandle`):
`memberHandlesFollow` (#1933) proves it from the premises in
[`LEAN-L12/1933.md`](LEAN-L12/1933.md).

**Why the pairs the serial order exchanges may be exchanged.** Such a pair is
a step of a taken member, or of a strand under it, and an adjacent step of a
strand outside that member. The strand that reached the site is joining, so it
is not the outside strand. A taken member takes no waiting step
(`MembersNeverWait`, proved). So it begins no atomic statement, closes no handle,
starts and joins no context and does not end the execution. Each condition of
`StepLabel.Independent`, or what `MayExchange` puts in its place, then follows
from the statement named (inferred, no proof written; `serialByExchanges`
decides the whole on the scripts). `ConcurrencyProof/MemberSteps.lean` states
this of a `MemberPair`: both steps from one machine, or one after the other with
only the second strand's own cleanup between. `MemberStepsApart` holds the first
four rows, with `Machine.LeavesShared` for two steps of one machine, and
`MemberStepsSpare` the rest. `MemberPair.mayPass` proves from the two that the
outside step may pass the member's, and the member's the outside one where that
does not end the execution. No absence of races alone gives the rows where a
cleanup stands between the steps, since its end of life may be what orders them.
`proof/Fixtures/MemberPairs.lean` decides both on the scripts:

| Condition | What gives it for these pairs |
| --- | --- |
| The sources concern different strands | One strand is under the member and the other is not. Two steps of one strand keep their order |
| No two accesses overlap where one writes | `PermissionSeparates` between two members' program accesses. Between a member and another strand, and for an object's release, `ChapterTwelveRaceFree`: two overlapping accesses are ordered by a start, a join or an object's use, and the rows below show that no such order stands between adjacent steps of the pair |
| They use no object both, unless each only adds a handle; `MayExchange`: one of the two events only adds or ends a handle, and neither step ended a shared object's last | A member's uses are creations, shares, ends of handles and claims of words private to it (`SitesFaithfulIn.wordPrivate`). No strand outside holds a handle of an object the member created before the join. The member ends no handle of a shared object it was given (`MembersEndNoOutsideShared`); one it took itself is not the last, since the one it was taken from outlives the member (`HandlesCountedIn`, `RowsStayLocalIn`). An outside step that ends an object's last handle leaves the member none to use. The end of life and release of a frozen or one-word object are no steps of their own after a drain |
| Where one claims a word, the other accesses no part of it | A member accesses only words private to it (`SitesFaithfulIn.wordPrivate`), which no strand outside it reaches |
| Neither starts or joins the other's strand | The member starts and joins no context, and only the site's starter joins the member (`MembersJoinedByStarter`) |
| Neither ends the execution | The member does not. An outside step that does is the last, and is taken off before the rearrangement (`LateAside`) |
| Neither changes what the other's guard read | The member tests no guard. Beside an outside strand's guard it claims no word that strand reads (`SitesFaithfulIn.wordPrivate`), and begins and completes no statement. It writes no state of the guard's object, since only members of a site in that object's statement reach the state and no guard is tested while a statement holds the object (`AtomicExclusive`); and it writes no binding the test reads, since the test reads places of its own frame (`RowsStayLocalIn`) and contexts are apart (`StartedStrandIsolated`) |
| Neither names a binding of an activation the other began, ended, left, dropped or joined | A step names places of its own frame or reached by references it holds (`RowsStayLocalIn`). References stay in their context (`ReferencesStayInContext`), and a member's reach the activations of its own and of the waiting strands above it, which no adjacent step changes |
| Neither begins a new lifetime of a binding whose scope the other ends | The same |
| No guard read a binding of an activation in the other's `acts` | The test's reads are of its own frame (`RowsStayLocalIn`), and no other strand's step begins, ends, leaves, drops or joins that frame's activation (`FrameReach.kept`) |

The scripts `closesSee` and `nestedStuck` show the premise on shared handles in
the third row needed. For the second row there is no such script.

**How the three proofs may go** (inferred; of these `CleanupTransfers` is
proved).

- `CleanupTransfers`, by the parts above. That a drain gives one form in every
  order, and that a step passes the cleanups beside it, also where it ends
  handles of the same objects, is proved, and so are the statements of
  drained steps: that equivalent machines take the same ones, and that two of
  them exchange or pass. `FrameRepeats` is of reached machines, and its proof
  is of every machine with the properties `FrameSample.Framed` names, so it
  reaches one whose handles are counted otherwise (`frameRepeatsRecounted`).
- `TakenReordersToSerial`: get the premises by `cleanupPremises_of`. Take the ending step off, if there is one. Map the
  other steps to drained steps by projection, bring them to the serial order by
  `Confluence.Exchanges.rearrange`, and expand each. Where the last machine
  owes nothing, finish the cleanup, so that the whole store matches. Take the
  ending step from the end of the serial part, and read the environment with
  `OrdersReadBack`.
- `LateStepsLeave`: from the frame statements, the cover and the invariants. It
  uses neither of the other two.

### One level of nesting at a time

`ConcurrencyProof/SerialLevels.lean` compares two choices that differ at one
level of nesting. `Env.below env L` takes the sites `env` takes that origins
of length less than `L` reach. `below 0` takes none, and a finite execution
under `env` is one under `below B` for some `B`, since an origin's length
bounds how deeply it is nested. Between `below (L + 1)` and `below L` only the
sites of origins of length `L` differ, and a member of such a site overlaps
nothing inside under either.

`LevelRelated` relates a serial machine `m` of `below L` to one `n` of
`below (L + 1)`. Each differing site of `n` that still waits at its join is put
back on its starter's stack by itself, from `n` (`Machine.lowered`). At each
root, activation and strand `m` holds what a site put back makes of it, and what
`n` holds where none changes it (`Merged`, `Machine.LevelHolds`). Putting the
sites back one after the other would need a proof that their order does not
matter. For one site (`LevelSite.lower`):

- the copies of the members that completed are reduced into the cells by the
  join's own `reduceCells`, and their activations are gone, as each return
  leaves them in order;
- the member that takes the steps, the first that has not completed, has its
  frames and its owed steps on top, then come the first frames of the members
  after it and the starter's own;
- each cell and each binding of that member hold what a run of the member
  alone leaves that starts with the in-order values in its copies
  (`LevelSite.varied`). They are not computed from the copy: a value read from
  a cell can pass through the member's own temporaries before it is written
  back [PAR-4], so in order those hold other values than in the taken member.
  `MemberSite.Contributions` compares this run with the member's actual run,
  whose position `MemberPosition` gives. A copy that holds nothing leaves its
  cell empty: a member that has taken or released the value and not yet
  written it back has emptied the cell in order (`releaseRewrite`,
  `markRelease`, `takenCell`, `launchWhileTaken`). What a copy holds can be put
  into its cell (`LevelSite.Open`), which `refInCell` shows is a condition.

Seven statements between adjacent levels give the piece
(`serialMatchesInOrder_of`, `ConcurrencyProof/Serial.lean`). All seven are
proved, and with them the piece (`serialMatchesInOrder`,
`ConcurrencyProof/SerialBackProof.lean`); section 7 lists them. A step of the level above is matched by one of the level below, except
that a ready join of a differing site is matched by no step, its reduction
being done below already. The statements name the source below
(`StepSource.under`): the starter for a member of a differing site, and the same
source for any other. Without the name a step of another context would match
as well (`twoLoops`), and direction (a) could not use the statement. Direction
(b) goes down from the taken choice level by level, and direction (a) goes up
from the choice that overlaps nothing, where a step below may need such joins
first and is defined above because no strand is stuck.

`Fixtures/NestingLevels.lean` decides each of the seven at every pair of
machines the two sides reach together from the start, over every serial
interleaving of the scripts it names, nested sites and contexts among them,
and each guard names the kinds of step it met. `copyWrite` and
`divergentCell`, which the premises exclude, fail there. The scripts are
small, so this is a check of the statements and no proof of them. The first
form of the relation passed in the `proof` check of 41facf976 (run 51393880811),
and `releaseRewrite` and `markRelease` then showed it false (5ec0b0b50, run
51474608787): it left the old value in the cell of an empty copy. The guards
fail with that form put back (run 51482494496), with a member matched to
itself (run 51482497523) and with one of two open sites left out (run
51482501002). Two trials of the first form with a wrong
relation failed five of its guards each: with the running member's contribution
left out of the cell (4562fd732, run 51393875555) and with the first completed
copy skipped by the reduction (6ee689327, run 51393875807).

Before a proof of any piece is written, block A states each lemma the
pieces exchange as a closed `Prop` and tests it over every interleaving of
the fixture scripts, as item 503 did for the local properties of
determinism: a false lemma fails a `#guard` before anyone proves from it.
It also proves the three simulation statements from the three pieces, so
that the pieces are known to fit before a block proves one.

## 7. How the work divides

Block A is item 514. The blocks after it take block A's statements as
premises, as items 798 to 803 take item 511's. Each block is an item and
writes one file under `proof/Whitefoot/ConcurrencyProof/`, which block A
creates with its module comment and its import line, so that blocks
written at once edit no adjacent lines. A block with undischarged premises proves
`x_of (h₁ : S₁) … : X` from the statements the column "May take as premises"
names and leaves `X` open (section 8).

| Block | Item | File | Proves | May take as premises | Splits the step function |
| --- | --- | --- | --- | --- | --- |
| A | 514 | `Concurrency.lean`, `ConcurrencyLemmas.lean`, `Rearrange.lean`, `ConcurrencyProof/Observables.lean` | the corrected statements of sections 1 and 2, each with its instance first; `AccumulationRecombines`, `MarkRecombines` and `AccumulationAnyTree` over a carrier; the shared statements below, each decided on the fixtures; `Confluence.Exchanges.rearrange` and `exchanges_of`; `permissionKeepsInOrder_of`, `hostEffectsFollowSharedState_of` and `nonCompletingIteration_of` | the three pieces and `ChapterTwelveRaceFree`, for the three simulation statements; the exchange statements, for `exchanges_of` | no |
| S | 823 | `ConcurrencyProof/Judgments.lean` | `CertificateGivesDisjointness`, `NoLinearSelfHandle`, both proved (PR708) | nothing | no |
| F1 | 824 | `ConcurrencyProof/FrameRows.lean` | `FrameRows.repeats`, the conclusion of `FrameRepeats` at the steps of the class of rows: a row that goes on, calls, makes a tail transfer, returns, makes a host call, takes an input or ends the execution, the resume of a strand at a host call, and the host's production and termination | nothing; rests on the shared lemmas of `FrameReads.lean`, on `Pair` of `FrameSample.lean` and on the count of host effects of `StepCounts.lean` | yes |
| F | 825 | `ConcurrencyLemmas.lean`, `ConcurrencyProof/FrameReads.lean` | the corrected `ReadsAgree`, `FrameRepeatsFor` and `StepLabel` of section 3; `FrameFromEvents`, proved; the lemmas F1 to F3 share: a row, a lifecycle write and the end of an activation taken alike, and the operations of a step that keep the agreement | nothing | yes, once, in `StepWalk.lean` |
| F2 | 1859 | `ConcurrencyProof/FrameObjects.lean` | `FrameObjects.repeats`, the same at the class of objects: creation, share, close, scope exit, the beginning and end of an atomic statement, an owed release or end of life, and the steps of a begun statement | nothing; rests on the shared lemmas of `FrameReads.lean` | yes |
| F3 | 826 | `ConcurrencyProof/FrameSites.lean` | `FrameSites.repeats`, the same at the class of sites: an overlap site under either choice, a start, a join, and the step of a strand that is joining | nothing; rests on the shared lemmas of `FrameReads.lean` and on two steps built side by side in `FrameSample.lean` (#1873) | yes |
| W | 1197 | `ConcurrencyProof/StepWalk.lean`, `ConcurrencyProof/FrameStep.lean` | `FrameWrites` and `FrameRecords` whole, proved, by one walk over every kind of step that `ConcurrencyProof/MemberRestrict.lean` shares | nothing | yes, once, in `StepWalk.lean` |
| I | 827 | `ConcurrencyProof/HeldLive.lean`, `ConcurrencyProof/Invariants.lean` | `MembersJoinedByStarter`, `HolderPrefixesMembers`, `ReferencesStayInContext`, `HeldObjectsLive`, all proved | nothing | yes, once, in `HeldLive.lean`; `ReferencesStayInContext` takes the ordinary run's invariant (`MemberOrdinaryControl.lean`) |
| G1 | 828 | `ConcurrencyProof/Guards.lean`, `ConcurrencyProof/FrameReach.lean` | `GuardHoldsAtEffect`, `GuardChangesOnlyByWrites`, both proved. `FrameReach.lean` says of no guard: a frame below another stays while that one does, a starter's frame stays while the strand it started has one, and so no step of another source ends an activation a waiting strand's frame may name (`FrameReach.kept`) | nothing; it uses `frameWrites` and `frameRecords` | yes |
| G2 | 829 | `ConcurrencyProof/Holding.lean` | `ReadOnlyNeverWrites`, `AtomicExclusive`; `FrozenNeverChanges` is proved in `MemberObjectPlaces.lean` (#1130) | the frame statements, the invariants, `ReachableWellFormed` | yes |
| R1 | 830 | `ConcurrencyProof/Separation.lean`, `LaunchAccesses.lean`, `StepEvents.lean` | `StartedStrandIsolated`, `PermissionSeparates`, both proved. `LaunchAccesses.lean` says of every interleaving that an access below a launched member is at its own storage or under no cell of the launch, and that two members of one site are of one launch; `StepEvents.lean` says whose events a step makes | nothing | yes, in `StepEvents.lean`; the accesses below a member go through `JoinWrites.stepMoves` |
| R2 | 831 | `ConcurrencyLemmas.lean`, `ConcurrencyProof/RaceFree.lean` | the six statements and the composition of [the three parts below](#the-three-parts-of-race-freedom): `chapterTwelveRaceFree_of` | `BindingsOrdered`, `StatesOrdered`, `HandlesOrdered`, `FrozenWordsOrdered` | no |
| R2a | 1930 | `ConcurrencyProof/StrandOrder.lean`, `StrandTrace.lean`, `OwnProofs/ConstantsKept.lean` | `StrandsOrdered`, `ActivationsOrdered`, `BindingsOrdered`, all proved. `StrandTrace.lean` says what the trace holds of each strand's start and join | nothing; it uses R1's theorems and `StepEvents.lean` | yes: the split of `HeldLive.lean` also gives the recorded starts, and `StrandTrace.lean` splits a step at a join |
| R2b | 1932 | `ConcurrencyProof/StateOrder.lean`, `StateAccesses.lean` | `StatementUsesOrdered`, `StatesOrdered`, both proved. `StateOrder.lean` orders the uses in the statements on one object from what a trace says of them; `StateAccesses.lean` proves that of every execution and says which statement, creation or cleanup each access to a state belongs to | nothing; it uses `strandsOrdered`, `permissionSeparates` and `atomicExclusive`, and `StepUses.lean` for the source of each access; `StatesOrdered` is the first half of `StatementUsesOrdered` (`statesOrdered_of_statementUses`) | the completion and the point of a statement, in `StateAccesses.lean`; the rest in `StepUses.lean` |
| R2c | 1931 | `ConcurrencyLemmas.lean`, `ConcurrencyProof/HandleOrder.lean`, `HandleWitness.lean`, `HandlePlaces.lean`, `StepHistory.lean`, `StepUses.lean` | the statements `StatementUsesOrdered`, `HandlesMove` and `HoldersKeepOrder`; `HandlesOrdered` and `FrozenWordsOrdered` as `handlesOrdered_of` and `frozenWordsOrdered_of`. `StepUses.lean` gives each use of an object in a step its source | `StatementUsesOrdered`, `HandlesMove`, `HoldersKeepOrder`; `HandlesOrdered` for the second; it uses the first two theorems of R2a | yes, in `StepUses.lean` |
| R2d | 1949 | `ConcurrencyProof/HandleMoves.lean` | `HandlesMove` | nothing | through `StepWalk.lean` (inferred) |
| R2e | 1950 | `ConcurrencyProof/HolderOrder.lean` | `HoldersKeepOrder`, proved | nothing; it uses the theorems of R1, R2a, R2b and R2d | no (inferred) |
| E | 1873 | `ConcurrencyLemmas.lean`, `ConcurrencyProof/StrandOrigins.lean`, `StepActs.lean`, `StepCounts.lean`, `StepSquare.lean`, `FrameSample.lean` | `FrameActivationsExist`, `StepCountsFromEvents`, both proved; `StepSquare.commute`; and, in `FrameSample.lean`, two steps built side by side (`Pair`), on which F1 and F3 build, the whole conclusion of `FrameRepeatsFor` for a start, which F3 uses, and, as a trial, that for a share, which F2 deletes where it does not use it | `FrameRepeats`, `EventsStayWithTheirStrand` | yes, once, in `StrandOrigins.lean`, and in `StepCounts.lean` for the ordered effects |
| X | 832 | `ConcurrencyProof/Exchange.lean`, `IndependentReads.lean`, `StepKeeps.lean`, `WordAccess.lean`, `StepOrders.lean`, `StepCounts.lean` | `OrdersReadBack`, proved; `StepsExchange` and `StepsExchangeDiamond` as `stepsExchange_of` and `stepsExchangeDiamond_of`; the clause of `StepLabel.Independent` on the words a step claims | for the two exchanges alone, `FrameRepeats` and `EventsStayWithTheirStrand`; it uses the theorems of E, I and W and `FrameFromEvents` | yes, in `StepKeeps.lean` for what a strand's record keeps, in `WordAccess.lean` for the accesses at an empty word, and in `StepCounts.lean` for the ordered effects, the split E shares |
| Y | 778 | set by item #778 | `AlikeRespectsSteps`, `EventsStayWithTheirStrand` | nothing | yes (inferred) |
| M1 | 833 | `ConcurrencyProof/SerialLevels.lean`, `ConcurrencyProof/Serial.lean` | the relation between adjacent levels, the seven statements [below](#the-seven-parts-of-piece-1), and `SerialMatchesInOrder` (piece 1) from them (`serialMatchesInOrder_of`); proved outright by `serialMatchesInOrder` in `SerialBackProof.lean` (#1861) | nothing; it uses the theorems of the seven parts | only where a step reads the choice |
| M2 | 834 | `CleanupTransfers.lean`, `ConcurrencyProof/CleanupSteps.lean`, `ConcurrencyProof/Reorder.lean` | the statements of the three blocks below, each decided on the fixtures; `drainedExchanges_of`; `CleanupPremises.defined`; and `cleanupPremises_of` | the statements of `CleanupTransfers`, for `drainedExchanges_of`; `ChapterTwelveRaceFree`, for `cleanupPremises_of` | no |
| M2a | 1869 | `CleanupTransfers.lean`, `ConcurrencyProof/CleanupMachines.lean`, `ConcurrencyProof/MemberSteps.lean` | the corrected statements of `CleanupTransfers`, those of its parts and those of a member's step, each decided on the fixtures; `distinct_of_reaches`, `drain_distinct`; `cleanupTransfers_of`, which gives `CleanupTransfers` (#1960); `MemberPair.mayPass` | the statements of M2a1 to M2a4, for `cleanupTransfers_of`; those of M2b1 and M2b2, for `MemberPair.mayPass` | no |
| M2a1 | 1961 | `ConcurrencyProof/CleanupOrder.lean`, `CleanupReached.lean`, `CleanupSettle.lean`; states in `CleanupMachines.lean` | `CleanupsSettle`, proved, and `CleanupFinishes` from it; `Machine.SameButOwners.drained`; `cleanable_of_reaches` | the invariants, `ReachableWellFormed` | yes, in `CleanupReached.lean`, for what a strand owes |
| M2a2 | 1962 | a file of its own; states in `CleanupMachines.lean` | `StepBesideCleanup` | `CleanupsSettle`; `Machine.SameButOwners` and `Machine.SameButOwners.drained` (`CleanupOrder.lean`), for the machines after a cleanup and the step, which may differ in who owes an inner object's cleanup; the frame statements, the invariants, `ReachableWellFormed` | yes (inferred) |
| M2a3 | 1963 | `ConcurrencyProof/FrameRepeated.lean`, `EquivalentSteps.lean`, and the files of F1 to F3, whose premise it widens | `FrameRepeats`, `FrameRepeatsRecounted`, `StepsExchange`, `StepsExchangeDiamond`, `DrainedStepsRespect`, and from it and the other parts `DrainedStepsExchange`, `DrainedStepsPass`, `CleanupExpands` and `CleanupTransfers`, all proved | nothing; it uses the theorems of F1 to F3, X, Y, M2a1, M2a2 and M2a4 | no |
| M2a4 | 1964 | `ConcurrencyProof/DrainedExchange.lean` and the files `LEAN-L12/1964.md` names | `DrainedStepsExchange` and `DrainedStepsPass` as `drainedStepsExchange_of` and `drainedStepsPass_of` | `FrameRepeatsRecounted`, `EventsStayWithTheirStrand`, `DrainedStepsRespect` | yes, in `HandleCounts.lean` |
| M2b1 | 1958 | a file of its own; states in `MemberSteps.lean` | `MemberStepsApart` | `StartedStrandIsolated`, `PermissionSeparates`, `ChapterTwelveRaceFree`, `AtomicExclusive`, `TakenMemberStepsDefined`, the invariants | no (inferred) |
| M2b2 | 1959 | a file of its own; states in `MemberSteps.lean` | `MemberStepsSpare` | `StartedStrandIsolated`, `AtomicExclusive`, the invariants, `MembersNeverWait` | no (inferred) |
| M2b | 1870 | `ConcurrencyProof/Reorder.lean` | `TakenReordersToSerial` (piece 2), through `Confluence.Exchanges.rearrange` and `drainedExchanges_of` | `CleanupTransfers`, `MemberStepsApart`, `MemberStepsSpare`, `OrdersReadBack`, the frame statements, `PermissionSeparates`, `ChapterTwelveRaceFree`, the invariants | no (inferred) |
| M2c | 1871 | a file of its own | `LateStepsLeave` (piece 3) | the frame statements, the invariants | no (inferred) |
| Z | 822 | `ConcurrencyProof/Theorems.lean` | each statement's theorem from the blocks' theorems, the three simulation statements by block A's theorems, and the table's rows including `TakenMemberStepsDefined` | every statement above and the five parts of #1031 below, with their premises proved by then | no |

Blocks R1, R2 and M2a to M2c start from the statements items 833 and 834
corrected: R1, R2 and the parts of R2 read `CoveredIn` through `StepsFaithful`,
M2b and M2c prove pieces 2 and 3, M2a1 to M2a4 what M2b takes of the moved
cleanup, and M2b1 and M2b2 what it takes of the pairs it exchanges. M2a merges
first. The others can then be written at once, but for M2a3, which waits for F1
and F2.

One block for the whole proof of `CleanupTransfers` was replaced by these parts:
the corrected statements would wait for 5,000 to 7,000 lines, by a guess, while
the reordering proof was written against false ones. The corrected statements in
one item and the four proofs in turn in another was not taken: one part held up
would hold up the rest, and one review would cover all of them.

One change with the whole proof that an overlapped execution is rearranged was
not taken: its three parts could only be written one after another and would
merge much later.

### The three parts of race freedom

A conflict's two places have one root, and [EXEC-4] orders accesses by the
kind of the root. So `ChapterTwelveRaceFree` follows, by induction on the
execution, from what one step adds. `StepEstablishes` assumes the premises of
`ChapterTwelveRaceFree` after the step, no race before it, and
`HandlesInOrder` before it: each object's creation happens before its later
uses, and each use before a later end of the object's life.
`chapterTwelveRaceFree_of` carries both through the induction. The parts are
items of their own (#1930, #1932, and #1931 with #1949 and #1950), which can be
proved at once.
One item for the statements and every proof was not taken: an error in a
statement would be found late and, in a proof two to three times the first
estimate (a guess), one part that is held up would hold up the others.
The handle part is itself three items. One item proving it in order was not
taken: an error in a statement would show late, while with the statements tried
on small programs first, the two proofs can be written at once. Proving the
order of every use in two atomic statements inside the handle part was not
taken: the shared-state item proves the same order, and the one argument would
be written twice.

The table lists each statement, what it says, and which statement gives each
step of its argument. The first three are proved in `StrandOrder.lean` and
`StatementUsesOrdered` in `StateAccesses.lean`, and `HandleOrder.lean` proves
the last two from the statements they name. The arguments of the other two are
proposals.

| Statement | Says | Argument, with what gives each step |
| --- | --- | --- |
| `StrandsOrdered` | of two uses, the earlier happens before the later, or a started context contains one strand and not the other, or the two are `Apart` | proved. Climb from each strand through the starters of members (`Under`); each climb ends at a context. Two contexts are separated by the one that does not prefix the other. Under one context, one strand is above the other or two members of one starter are. The facts of `StrandTrace.Log` below then give the `start`s down to a strand and the `join`s up from it. |
| `ActivationsOrdered` | what a strand used before or in the step that begins an activation happens before each access to a binding of it | proved. Where a context separates the strands, `StartedStrandIsolated` leaves only the context the step starts, whose `start` follows the step's uses and comes before every event below it. Two taken members do not occur: an access to a binding of the activation is made from an origin that extends the activation's, or by the join that reads a member's copy (`StrandOrder.near`). It does not take `PermissionSeparates`. |
| `BindingsOrdered` | a step leaves no race on a binding or a named constant | proved. `StrandsOrdered` leaves two cases. A context that separates the strands: `StartedStrandIsolated` puts the binding on one side. Two taken members: `PermissionSeparates`; the exception for an object's release is of no binding. No access writes a constant: `reaches_spares_constants`. |
| `StatementUsesOrdered` | a step leaves no race on a shared object's state (`StatesOrdered`), and each leading use of the step that made the earlier access happens before the later access | proved. Each access to a state is made by a strand that reaches it, or is the write of its creation, or follows the end of the object's life on its strand (`StateOrder.accesses`). A strand that reaches the state is under the one that holds it with no context between, so each leading use of its step is in that one statement (`reached_in`). Within one statement: `StrandsOrdered` and `PermissionSeparates`. Two statements: a statement takes effect only where no strand holds the object, so the earlier one's `atomicEnd` comes before the later `atomicEffect` (`history`). The creation before a statement's begin, or before the last handle's end, both of earlier steps: the assumed `HandlesInOrder`. The last end of a handle, the end of life and the release: the direct order of the first two, and one strand for the last two. |
| `HandlesMove` | a handle a step leaves somewhere new was taken elsewhere, or the step creates or shares the object or begins a statement on it; a handle taken and put nowhere is ended; a handle ended or closed was held | [below](#the-proofs-of-the-two-layers-of-the-handle-part) |
| `HoldersKeepOrder` | the creation of a live object, where a step made it, comes before whoever reads a holder of its handle, and each leading use of a step that used the object before whoever takes some holder's handle, or before a handle's end | [below](#the-proofs-of-the-two-layers-of-the-handle-part) |
| `HandlesOrdered` | a step keeps `HandlesInOrder` | An object the start brings was created before every later event (`start_first`). For any other, a use of the program reaches the object through a handle the step read or took, or through the strand's statement: `HoldersKeepOrder` puts the creation before it. A handle under a frozen value leads to that value's creation, by induction on `SelectsHandle`. When an object's life ends its count is 0, so no holder is left and `HoldersKeepOrder` puts each leading use before a `handleEnd`, which the direct order puts before the end of life. |
| `FrozenWordsOrdered` | a step leaves no race on a frozen object's value or a word | the only write of a frozen value after its creation is its release: the creation and the end of life are ordered with every read by `HandlesOrdered`, and the release follows the end of life on its strand. No read comes between those two: `HandleSources`, in `StepsFaithful`, asks a live object with a positive count at each read. `HandlesInOrder` does not say it (`lateGuardRace`). Two accesses of a word that are both shared effects have the shared order; a word's creation and release are as for a frozen value. |

`StrandTrace.Log` holds at every machine an execution reaches (`logged`), and
the other two parts may use it. It says of each strand `w` but the root:

- the start of `w` comes before each event of `w`;
- for a member of a taken site, its starter recorded that start, and either
  is joining `w` still, or recorded the join after the last event of `w`, which
  has completed;
- between that start and that join, or the end of the trace, the starter
  makes no use and starts only `w` and its siblings;
- the strand that recorded an event is the longest that prefixes the event's
  origin.

No access an execution records writes a named constant
(`reaches_spares_constants`, `OwnProofs/ConstantsKept.lean`). `StepWalk` says
for it that the events a step appends apart from its named operations write no
place.

Two facts a part has to prove for itself, since no statement of
`theorems.txt` gives them:

- The order from an object's count of handles to its `handleEnd` events: the
  fourth clause of `HandlesMove` (R2d). `ReleaseTrace` has it of a realized
  program only.
- A handle inside a frozen value, by induction on `SelectsHandle`: proved
  (`HandleOrder.select_then`).

`Fixtures/RacePartCases.lean` decides each statement's conclusion at every
step of every interleaving of the scripts that meet the premises, among them
one in which a started context takes the only handle of a frozen object out of
a shared object's state, reads the value and ends the last handle
(`frozenThroughState`). It also shows each conclusion false where a premise or
an order is missing. It does the same for the three statements of the handle
part, with the two halves of `HoldersKeepOrder` apart. This tests the
statements; it proves none of them.

#### The proofs of the two layers of the handle part

A *leading use* of a step is a use that ends no handle and that no creation of
the step comes before (`LeadingUse`). `StatementUsesOrdered` cannot speak of
every use: a statement's completion makes `atomicEnd` and then `handleEnd`,
and the next statement on the object is ordered after the first alone. The
form without the restriction is false of `frozenThroughState`
(`Fixtures/RacePartCases.lean`).

What follows is the proposal made for the two statements before their proofs;
sizes are guesses. How the proofs go is in [1949.md](LEAN-L12/1949.md) and
[1950.md](LEAN-L12/1950.md).

`HandlesMove` (#1949, 900 to 1,300 lines) takes no premise.

- Relate `Held.handleList` to the places that hold a handle: the count is the
  number of such paths, monotone and strict in them. `HandlePlaces.handle_place`
  gives the path of a handle and `held_pos` that a holder makes the count
  positive.
- Then follow each kind of step by `StepWalk`. `frameWrites`, `frameRecords`
  and `frameFromEvents` give what is untouched.
- For the last clause, the machine refuses to end a handle of an object whose
  count is 0, and the handle a row ends came from a place the row consumed or
  wrote before, or from the strand's statement.
- `MemberHandles.lean`, `HeldLive.lean`, `OwnProofs/HandleCount.lean` and
  `OwnProofs/HandleMoves.lean` may have the lemmas already.

`HoldersKeepOrder` (#1950, 800 to 1,200 lines) is an induction on the
execution. The absence of a race and `HandlesInOrder` at the last machine give
those of each earlier one. (A) names its half on the creation and (B) its half
on the uses. Both speak only of what steps did: a handle the start holds in an
argument, in the caller's storage or in an object's value was put there by no
step, and (A) would fail of its object's creation. `HandlePlaces.start_first`
puts each event of the start before every later one.

- A step that takes or shares a holder and puts one passes on what was settled
  or seen: its uses are one strand's, in one step, and it wrote the new place.
  For a share, (A) goes on by `HandleOrder.settled_then`. A step that takes a
  handle and puts none makes `handleEnd o`, and what was seen happens before it.
- A place under a binding or a state, taken by a conflicting access:
  `HandleOrder.seen_then`. One argument serves both roots.
- A binding that a join drops: the joining strand's id prefixes the joined
  one's, so their uses are not `Apart`. The first activation of a completed
  context holds no handle; this needs a lemma from the check at the last
  return and from isolation.
- A guard that reads its words again, for (B): `membersNeverWait` shows the
  strand is under no taken member, and `referencesStayInContext` covers a
  binding reached through a reference. `HandleOrder.guard_then` is the use.
- A handle under a frozen value `t`: (A) and (B) for `t` itself. A release of
  the root of `t` follows `endOfLife t` on its strand.

### The seven parts of piece 1

Each part is an item of its own and proves one statement in the file that
states it, under `ConcurrencyProof/`. They rest on item 833, on item 1863, which
corrected the relation and proved the shared statements on steps outside the
open sites, and, where a running member's step is concerned, on item 1965. Each
may use the frame statements, the member statements of #1031, the invariants
and `ReachableWellFormed`.

The corrected statements and every proof in one item was not taken: the
corrections would wait for eight to fifteen thousand lines, by a guess, while
the reordering proof was written against false statements.

The lemmas the parts share come from those two items (1863 and 1965). Three
other ways were not taken. One part writing the shared lemmas with its own proof:
the other parts would wait longer, the corrections would reach main later and
the review would be long. Each part writing those it needs: the same proof would
be written three times, unified at the merge and changed in three places later.
One item for all the shared lemmas: every part would wait for the remaining
proofs, 2,000 lines or more by a guess, and the review would be longer.

| Statement and file (add `.lean`) | What it says of two adjacent levels |
| --- | --- |
| `SerialRows` | A row that goes on, steps on an object, makes a host call or takes an input, and each step of an atomic statement, matches one step below. |
| `SerialCalls` | A call, a return and a tail transfer match one step below. A member's last return is where the next member takes over. |
| `SerialPending` | A release, an end of life and the drop of a replaced activation match the same step below. |
| `SerialLaunch` | The step that reaches an overlap site matches the one below, which at a differing site pushes the members' frames. |
| `SerialJoin` | Split by whether the same strand waits at a join below. It does not: a join whose joined strands all completed, none included (`Machine.JoinReady`), is defined and not late, and the machine below stays related without a step. It does: the same strand joins below too. |
| `SerialOthers` | The host's steps, the resumption of a waiting host call and the rows that start or join contexts match one step below. |
| `SerialBack` | Taking the six others: a step below is matched by steps above; a final below whose members returned leads to a final above with the same store; and where nothing serial is left above, nothing is below, and the states no strand holds, and at a settled machine the stores, agree. |

**What the seven share.** `SerialShared.lean` states it, and
`Fixtures/SerialShared.lean` decides each statement on the scripts but
`SerialTurnKept`, `MemberRunsExtend` and `MemberEffect`. A site has a region, the
roots and activations that putting it back may change (`LevelSite.region`,
`LevelSite.actRegion`), and the relation is read region by region
(`Machine.LevelAt`). The proofs are in the files the table names.

| Statement | Proof | What it says | Used by |
| --- | --- | --- | --- |
| `LowerLocal` | `lowerLocal`, `SerialApart` | Putting a site back changes its region and its starter's record alone, and depends on nothing else. | all |
| `SitesApart` | `sitesApart`, `SerialApart` | Two sites of one level open at once are of different contexts and their regions are apart. | #1864, #1865 |
| `RelatedByRegion` | `relatedByRegion`, `SerialApart` | `LevelRelated` holds exactly where the machines agree site by site. A step of `n` alone, a site fewer and a site more are shown by it. | all |
| `OutsideKeepsOpen` | `outsideKeepsOpen`, `SerialOutside` | A step of `n` outside a site leaves it open and leaves what putting it back gives, whether or not the level below takes a step. | #1864, #1865, #1866 |
| `OutsideKeepsBelow` | `outsideKeepsBelow`, `SerialBelow` | Such a step below changes nothing at the site. | #1864, #1866 |
| `SerialTurnKept` | `serialTurnKept`, `SerialBelow` | A source that is not late has its turn below exactly where it has it above. | all |
| `OutsideRow` | `outsideRow`, `SerialOutsideRow` | A row outside every open site makes the same events and control at both levels, before its control is applied. | #1861, #1862, #1864 |
| `OutsideStepLowers` | `outsideStepLowers`, `SerialLower` | A whole step outside every open site is a step below and keeps the relation, but for a launch the two levels treat differently and the host's termination. | #1861, #1862, #1928, #1864, #1866 |
| `MemberStands` | `memberStands`, `SerialMember` | The starter below runs the member's frames, in its mode, owing what it owes. | #1861, #1862, #1928, #1864 |
| `MemberRowLowers`, `MemberPendingLowers`, `MemberCleanupLowers`, `MemberRunsExtend`, `MemberEffect` | open, #1965 | A step of the running member below is the one its run `varied` takes, the runs alone go on to where they compare again, and the ordered effects are the same. | #1861, #1862, #1928, #1864, #1867 |

Two of the open five are to be restated first, which was inferred from the
definitions and shown by no script. `MemberRowLowers` relates the whole stores
before the row's control is applied, while `MemberSite.Contributions` compares
the two runs only after a whole step. `MemberRunsExtend` has to take as a
premise that what the copies hold after the step can be put into the cells.

No proof in the table takes an open statement as a premise. The lemmas of
`MemberReplay*` were not generalized for this: they need completed children, a
starter that is a member, and isolated runs.

Each part keeps what no other uses: #1862 a member's last return, where the
next member takes over; #1864 the new site; #1866 the host's termination;
#1867 that a step below of a strand outside the open sites is one above.

**The five parts of #1031.** Item #917 corrects the premises of section 4,
keeps the five instances and both further checks, states the four component propositions in
`ConcurrencyLemmas.lean` and proves their composition. The other four
parts can proceed together once those statements are in place. Each takes
the other statements it needs as premises. These are the interfaces
and files under `proof/Whitefoot/ConcurrencyProof/`.

| Item | File | Statement and use |
| --- | --- | --- |
| #917 | `MemberDefined.lean` | `takenMemberStepsDefined_of` uses the prefix comparison at the endpoint and the local lemmas below to rule out a stuck step for each taken member. |
| #1032 | `MemberPlaces.lean` | `memberPlacesStable_of` derives `MemberPlacesStable` from the five place statements below for a prospective solo step and a waiting starter's reduction targets. |
| #1033 | `MemberTransfer.lean` | `memberStepTransfers_of` derives `MemberStepTransfers` (proved) from the row and pending statements below using the comparison of section 4. |
| #1126 | `MemberJoin.lean` | #1034 composes the five join statements below into `MemberJoinTransfers`, restoring the continuation from each supplied launch with the in-order cell values. The first step follows from the place and ordinary step statements given the successor facts. |
| #1132 | `MemberPrefixInduction.lean` | `MemberPrefixInduction` (proved) gives the family of launches at every unended finite prefix from the ordinary and join transfers, including when an earlier member never returns; `MemberPrefixes.lean` projects it to `MemberPrefixesMatch`, and `takenMemberStepsDefined_of_transfers` leaves only those two transfers as premises. |

`MemberComparison` distinguishes a `MemberPosition` from a `MemberWaiting`.
The former compares frames, program releases, counts and storage conditional
on protection from outside writes. The latter retains the launch, the
starter's prior position and the finished children's comparisons. The
induction in #1132 may take the place, ordinary and join transfers as
premises. None of these three takes the induction as a premise.
The composition uses all four at the endpoint and the machine's
`waitingAtJoin` for an incomplete join.
Block Z (#822) fills the remaining exact-type rows under section 8.

`MemberPosition.control` and `TargetsProtected` use `OutsidePreserves`
over every `stepAt` source between launch and comparison. For a production
the waiting strand's origin determines which subtree the step concerns.
In `Fixtures/MemberOrigins.lean`, `outsideProduction` launches two members
while another context waits. Before either member steps, the host writes
1 to that context's binding holding 0. The binding therefore fails
`OutsidePreserves` even though the waiting context has yet to resume.

**Place protection within the member simulation.** The composition
in #1032 keeps `MemberFacts` and both conclusions of `MemberPlacesStable`.
`ConcurrencyLemmas.lean` gives the five statements and the predicates
describing their witnesses. Each of the five statements below can be
proved independently. The cost is maintaining five statements
and their composition. A single proof could share private lemmas directly
but would tie the store argument to the last of the lifetime proofs.
Section 4 records which local implications Lean has already checked.

| Item | Statement and proof file (add `.lean`) | What the composition uses |
| --- | --- | --- |
| #1118 | `MemberPlaceFrame` (proved) | A reachable actual step preserves whether a place outside `InFootprint` exists and the lookup at every path it covers (`PlaceAgrees`). |
| #1119 | `MemberLineage` (proved) | From a taken member's birth to its unfinished position, recover the launch and index, joining starters, inherited redirects, holders and activation lifetimes. Identify an outside step by a separate started context or distinct branches at a common taken launch. Exclude outside accesses to the member's private bindings and outside changes of their activation membership. |
| #1120 | `MemberPlaceSources` (proved) | Given that history and agreement on the current frame's bindings, locate each `MemberNeeds` place in the frame, a solo access or a change of activation. Supply program covers, the sources of saved destinations and releases, and the earlier reads selecting handles, distinguishing fresh creation. |
| #1121 | `MemberOrdinaryPlaces` (proved) | `memberOrdinaryPlaces` proves footprint exclusion, including activation changes, given the history and either the sources of ordinary needs or `MemberSite.Targets` for waiting cells. |
| #1122 | `MemberObjectPlaces` (proved) | Given the history, sources and agreement on the ordinary needs of this same position, give `OutsidePreserves` for frozen and private word needs and `ObjectRetained` for each frozen or word need. |

**Launches and frame lifetimes (#1119).** `memberLineage` proves
`MemberLineage` directly. In the modules under
`ConcurrencyProof/MemberLineage/`, `Owner` identifies a frame's
strand by the longest strand prefix of its origin. Both choices at a
site reserve child numbers. An in-order member gets a frame on the
existing strand, so its origin can extend that strand's identity.
A return to a caller removes the top activation and writes the ordered
results to the saved destinations. A self-tail transfer keeps those
destinations on the replacement frame. Its pending drop names an
activation of the same origin absent from the new stack. Thus the drop
preserves every live frame on this strand, and uniqueness of the owner
protects frames on other strands. A strand's last return completes it
without popping the activation.

`Waiting` retains the suspended starter and its list of direct children.
`Preserves.history` fixes each enclosing launch at the protected member's
birth. On every path to the unfinished endpoint, completion persists
and a join cannot pass an unfinished child. The same starters therefore
still supply the inherited redirects and the object held by an enclosing
atomic statement. Within one context, `Preserves.fork` finds two distinct
indices in a retained list. `protect` excludes reads, writes and changes
to activation membership under the protected origin. This includes a
join's reads of completed children's copies and delivery of results.
For a waiting call the host step uses the waiting strand's origin.
The saved write destinations justify the accesses at production, and
the saved outcome justifies the result write on resumption. Immediate
delivery does both in the calling step. Host termination cannot precede
the unfinished endpoint because an ended machine takes no step.

`OutsideFootprint` uses the quantifiers of `OutsidePreserves` for the
exclusion in #1121. Consider any path from `start` to `u`, a step by `src`
to `v` and a path from there to `m`. If `¬ y <+: u.originOf src.concerns`,
the step must satisfy `¬ InFootprint u v p`. This includes writes the host
makes when it produces an outcome. Prepend the path from entry to
`start` to obtain reachability of `u` for #1118. This turns footprint
exclusion into `OutsidePreserves` for either interval.

At a `MemberPosition`, `bindingsAgree` first applies this argument to the
current frame's bindings using `MemberHistory.live` and `MemberHistory.outside`
from #1119. Thus `control` gives binding agreement for #1120 even without
a successful solo step. `MemberRowPlace` uses that agreement to locate
the isolated row's operands in the actual store. `MemberSavedPlace` uses
the actual store at the row that saved the operand. A return writes one
of the call's ordered destinations. A self-tail transfer preserves that
list and the suspended caller stack while replacing the callee activation.
Either a scope exit or a self-tail transfer can queue a release.
For program events `MemberSources` supplies the cover at the extended
solo execution. The strand lookups in `control` and `MemberNeeds` select
the same strand. Applying #1121, #1118 and `control` gives
`OrdinaryNeedsAgree`. This supplies the base reads for #1122.
Intermediate frozen reads remain inside its handle induction.
For a frozen need, `agrees` uses both outside protection and the lifetime
fact from #1122. Selection alone can survive cleanup as in section 4.
At a read, the concrete handle and the isolated `liveRoot` give
`ObjectRetained`. At a fresh creation this requires excluding an earlier
end of that identity on either side, allowing absent records. For other
roots `agrees` keeps the storage test from the need. No step of the
actual member at the endpoint is assumed.

The proof of #1120 uses the origin counters to exclude an earlier use of
the launched strand identity and to identify a fresh creation. On the
actual path it retains the selecting row with each call destination and
queued program release. On the solo path a non-receiving end of life
puts object cleanup first in the queue. Its consumption precedes any
further program access on that strand. This supplies the trace condition
for `ObligationsSound` at the extended prefix.

In `MemberObjectPlaces.lean`, `stepLaw` covers strand steps in both
executions. It tracks the creation event, the creating origin's count
and the pending releases of one object. Its record persists after death.
The proof checks each ordered result write and tracks the release queue
through a self-tail transfer and the drop of its old activation.

`stepCases` also covers the host steps in the actual execution. Production
uses the same `writePairs` argument as a return. Marking the new events
preserves their access kinds and the earlier trace. Termination adds its
event without changing storage or object lifetimes.

An outside step can change a frozen root only at creation or after death,
including a release queued by an earlier end of life. For a prospective
creation, `Valid.bound` and agreement on the creating origin's counts
rule out a record of that identity in either execution. For an existing
object, `coverReads` supplies ordinary agreement and protection of
intermediate frozen reads to the same induction as `selectedHandle`
in section 4. Each read gives a live handle in the actual store.
The two runs need no agreement on handle counts.

For a word, a row can also change the root by a claim. At that step
`noClaim` uses the creation event and the unbarred member's boundary
to recover confinement. Following the claimant's handle sources back
through frozen containers would require a read of a private binding
or a held object unavailable to the outside strand.

At a `MemberWaiting`, extend the birth in `paused` through the launch and
its suffix to obtain the starter's history at `m`. Give #1121 the launch
facts `(facts.sites b wait.launch).1` directly. They give selection and
cover at `b.before` and admission in `b.store`. The waiting branch needs
no solo source argument.

Protect one place per listed cell, `b.starter.reached cl.cell`. Both
families in `Cell.reductionAccesses` list a write with `claim = false`.
By `Access.defined` and `Access.admitted`, the write requires a binding
or a state whose object belongs to `b.starter.writes`. This also covers
an operation's read because every listed access has that same place.
The composition uses #1121 and #1118 from `b.start` to `m` and the equality
of places in `reductionPlace` to obtain `TargetsProtected`, even for a
potential mark or an operation with no contribution. No join event is needed.

**The two premises of the ordinary transfer.** In `ConcurrencyLemmas.lean`
`MemberTransfersFor` restricts `MemberTransferAt` by the actual strand's pending
list at entry. Each statement takes the same local agreement and gives
one `MemberStepResult`. When its effects are in turn, `MemberAdvance`
keeps the input launch through that very step, as required by the
prefix proof below. The endpoint proof still uses unconditional definedness.

| Statement | Separate proof after #1033 | Case |
| --- | --- | --- |
| `MemberRowTransfers`, proved | `MemberRows.lean` | Empty list. Execute the row, including a call, return, nested launch or the scheduling of releases. |
| `MemberPendingTransfers`, proved | `MemberPending.lean` | Nonempty list. Execute the head release or end of life, accounting for cleanup owed on only one side. |

In `Interpreter.lean`, `stepStrand` dispatches on that list before the
mode. `MemberControl` already requires the running mode. Filtering the
list by `Pending.programPlace` would put “life ended” in the row case
even though the actual strand must release the frozen root. Splitting
the unfiltered list suffices for `memberStepTransfers_of` in #1033.
Neither branch needs a successful actual step or the prefix induction
as an input. The two proofs can proceed independently after #1033.
`memberRowTransfers` (#1124) proves the first and `memberPendingTransfers`
(#1125) the second, and `memberStepTransfers` composes them.

**What a write needs beyond agreement at its place (#1124).**
`MemberPlacesStable` gives that the actual and the isolated store agree
at each place the member's next isolated step needs: the place exists in
both or in neither, and it and every place below it hold the same. That
settles each read and each consumption. It does not settle a write. A
vacant slot of an aggregate and a consumed entry of a map both exist and
hold nothing, and a map takes only `Option` values (`Sparse.pack`), so a
write of an integer succeeds at the first and fails at the second.
`proof/Fixtures/MemberRows.lean` has such a pair of stores. One bit is
missing: whether the place's direct parent is a map
(`Store.selectsEntry`). A write below an entry leaves an entry, so no
higher ancestor matters (`StorePut.putDefined`). A write of `none`, which a
consumption makes, packs at every parent and needs only that the place
exists.

`StorePut.Agrees` is the agreement at a place with that bit, and
`MemberParents.agreesNeeded` gives it at every needed place. A binding of
an activation of the member's own, a frozen value and a private word are protected as
whole roots, so the stores agree at the parent too. For the other
places, take the writes of the member's subtree, in either run, at the
parent or above it. Where there is one, its access is covered by the
same views as the needed place, so its own place is protected and the
stores agree there, the parent included. Where there is none, the parent
holds in both runs the kind of value it held at the member's launch: an
outside write at the parent or above it would overlap the needed place.

With that, the row runs to the same control and both stores receive the
same edits (`MemberRowRun.rowRuns`), and so does the control
(`MemberRowControl.controlRuns`). `MemberEdits.Edited` carries the
agreement of every other place across them, so the storage clause of
`MemberPosition` holds at the successor.

Three other ways were rejected. Equal shapes at every ancestor of a
needed place asks for more than a write reads, and would prove again what
`StateProof.setAt_isSome` already gives. A clause about parents in
`MemberPosition` would change a shared statement and each of its proofs
for a fact that follows from the ones it has. A premise that each value
written has its place's type would bring part L3 into part L12, and
`MemberRowTransfers` has no such premise.

**The six parts of #1126.** The architect chose this division for the
owner. #1034 keeps the field witness of section 4, corrects the shared
premise and proves the composition and first-step implication conditional
on the statements below and, for the first step, the ordinary step and
place statements. Each component can proceed from the
statements in `ConcurrencyLemmas.lean`. Section 4 gives the
counterexample to the single-child statement under the original
premises and its correction. Only the single-child statement
enters another of the five, as a premise of the ordered replay.
The files are under `proof/Whitefoot/ConcurrencyProof/`.

| Item | File and statement | Evidence to pass on |
| --- | --- | --- |
| #1127 | `JoinLaunch.lean`, `MemberJoinLaunch` | From the paused position and the actual launch, give the first step on the starter in isolation. Match the ordered entries, ids, keys, argument bindings, fresh activations, frames and origins. Keep the continuation below those frames, also for an empty list. |
| #1128 | `JoinAvailable.lean`, `MemberJoinAvailable` (proved) | From the waiting comparison, readiness and outside protection, give the live, separate targets with their rights and initial contents. Match each copy lookup to its child's isolated return. Include an absent mark, and an operation copy even with no contribution. At a map entry, give that the family writes only entries (`JoinAvailable.entries`, PRE-1). |
| #1129 | `JoinReduce.lean`, `MemberJoinReduce` (proved) | Given those locations and values, produce the actual raw step with empty effects. Show that each target agrees with the endpoint of every corresponding chain of `Family.Leaves` from section 4. Preserve other storage, remove exactly the child activations and restore the starter, its continuation, membership and counts. |
| #1165 | `JoinReplay.lean`, `MemberJoinReplay` | Transfer a completed child's execution from varied legal copies to its frame on the starter, given the corresponding inputs after earlier siblings. Give a finite segment, the values it leaves, its changes outside the copies and its remaining stack. The six parts below include return cleanup and origin counts. |
| #1158 | `JoinOrder.lean`, `MemberJoinOrder` | From the launch, available copies, reduction description and one-child transfer, compose the segments in entry order. Give their links, initial values, control, descendant counts and the protected storage comparison given agreement at the reduced targets. |

The proof of `memberJoinAvailable` compares two steps at the same endpoint.
If a target changed, outside protection puts a changing step below one
child. That child's isolated execution keeps the target. Its comparison
would therefore give agreement unless a step outside its branch also
changed the target. Both steps leave events in the endpoint trace, even
if witnessed on different paths. `JoinWrites.lean` tracks saved destinations,
queued releases and writes through nested launches. A write to a private
root excludes the sibling's cover. Otherwise redirection leaves only
writes covering the target from above, which the pair judgment excludes.
The argument also applies when the target is itself in an outer copy.

The former `JoinAvailable.children` also required each child's initial
activation to remain live. In `tailMembers` in `proof/Fixtures/MemberSteps.lean`,
an outer member starts two children with no cells to reduce. Each transfers
to a new activation, drops the old one and returns. The starter can join
them with neither initial activation in the store. The corrected statement
keeps the comparison of each indexed lookup and its type. An operation
requires an owned value even for the identity contribution. A mark can
be absent. Steps outside a child's branch preserve its copy bindings
until the starter joins, including the absence of a binding.

The proof of `memberJoinReduce` applies the lemma `suffix` to the whole
list of cells at column zero. The lemma proves that `reduceCells` succeeds
for any suffix at its starting column. Writing the first target preserves
every later target, including a sibling field under the same aggregate,
and every copy in a child activation, and whether each later target is a
map entry, which accepts only an entry. Reducing the remaining cells
preserves the first result. The children have no result destinations to
fill, and dropping their activations keeps every target. The proof uses
the chain only to identify the final value.

`memberJoinFrom_of` proves `MemberResume` for **each** start witnessing
the paused position at the given isolated machine. Choosing a different
start could change the interval of `OutsidePreserves`. For each supplied
start, #1034 extends the actual birth path through the committed join
and concatenates the old solo path, #1127's first step and #1158's
remaining path. `JoinOrdered.control` uses `MemberRetained` on the
committed successor and the endpoint of that path, giving the storage
comparison of the resumed `MemberPosition`. An empty site still requires
the first step and can have an empty remaining path. The raw step comes
from #1129.
Under the turn condition for that same step, `memberJoinTransfers_of`
returns `MemberResume` so the prefix proof can keep the launch assigned
to the waiting starter.

Given an actual join transition, `memberJoinFirstStep_of` uses
`MemberStepResult.preserved` to identify its successor and
`MemberWaiting.paused` to select a launch. Given `MemberFacts` at the
successor, the running position and the place and ordinary transfers
exclude a stuck first step. Neither
the join nor the first-step proof takes the prefix induction as a premise.
Section 8 keeps each remaining statement and the join open until its
unconditional proof is available.

**The seven parts of ordered replay (#1158).** The architect chose
this division for the owner. It divides only the last row above.
The goal of #1131 is to check the inner join example in section 4
against the quantified premises, under the lifetime comparison
`MemberRetained` that #1033 merged, and prove that the following six
statements imply `MemberJoinOrder`. At every solo return matching the
resumed control from the supplied pause, the example must show a
disagreement at a protected place selected by the old comparison. A
contradiction to the old `MemberJoinTransfers` can then use the actual
committed step without assuming a general replay theorem. Main no
longer has the old definitions, so that contradiction states them.

Every machine on a path from the start to the committed successor has
a trace that is a prefix of the successor's (`prefix_of_reaches` in
`MemberRestrict.lean`). The example therefore has to classify only the
machines whose traces are such prefixes. They differ in where the
silent steps fall, not in the order of the steps that record events.
By `Reaches.tail` the paths to the ready machine are among them.

**Proposed interfaces.** Fix the inputs of `MemberJoinOrder` through
`JoinReduced`. Start a prefix at `after`, the result of the isolated
launch. Index it by the entries already run, the remaining entries and
the current machine. An extension records the completed child's position
from the actual launch, the two starts and returns compared by
`MemberSite.Contributions`, the input and result of one replay, and
the links for every cell across those same two boundaries. No extension
requires agreement at the eventual join.

| Item | Statement to supply |
| --- | --- |
| #1159 | Relate the two launches already given. Supply initial target agreement and existence, the continuation, the fresh child origins and the counts outside their subtrees through readiness. |
| #1160 | Describe the effect on each path of writes, redirection, activation changes and cleanup on the actual and isolated paths. Retain the observations of section 4 at strict ancestors and give reconstruction from the observations. |
| #1161 | At each prefix supply the next child's activation and arguments, and agreement with the actual launch store at the ordinary non-copy program accesses of the child's isolated return from that launch (`MemberPosition` from `b.start`). Include held state. |
| #1162 | At the same prefix, against the same launch and return and given #1161's ordinary agreement, supply the frozen and private word accesses. At any completed prefix compare protected objects under the shared lifetime and confinement conditions, allowing different cleanup steps. Five parts (**What #1162 found**, below): #1162 the correction, the statements and their composition; #1599 the lifetime facts of objects; #1600 the inputs at a cut; #1601 the frozen values and #1602 the starter's words after the last child, corrected by #1602 and proved by #1639; #1604 proves the statement from them. |
| #1163 | Move both input results once to a varied legal start and its return: `CopyStarts` leaves the launch store's other roots and activations unchanged, and `Contributions` gives the same trace, object records and completed strand. With them and the supplied one-child replay, build a completed prefix with legal copy starts, target existence at each boundary, one sequence of segments, descendant counts and resumed control. For no entries the endpoint is `after`. |
| #1164 | Given that completed prefix and indexed target equality, establish agreement at all protected ordinary places, including enclosing records. Account for removed activations and protection over each child's own interval. |

The composition supplies the launch and path facts to the input proofs.
The lifetime proof then sees only actual launches and returns, never the
varied copy values. Only the input conclusion of #1162 enters #1163,
beside that of #1161. Apply its object
conclusion and #1164 to the **same** completed prefix from #1163,
splitting on `OrdinaryRoot` under the target equality hypothesis of
`JoinOrdered.control`. This keeps the hypotheses of the column
projection in `MemberJoin.lean` unchanged. Each proof can take the
other statements it needs as premises. Section 8 applies to the
composition as well as to the six statements.

**What #1131 states and checks.** `ConcurrencyLemmas.lean` states the
six parts over one context of the join, `JoinOrderInputs`, and one
inductive prefix, `JoinPrefix`, which starts at `after` and is extended
by a completed child's position, one replay and its links:
`MemberJoinStart` (#1159), `MemberJoinPaths` (#1160),
`MemberJoinInputs` (#1161), `MemberJoinObjects` (#1162),
`MemberJoinSegments` (#1163) and `MemberJoinStorage` (#1164). #1161
and #1162 compare the prefix's machine with the actual launch store
`b.start.store` at the accesses of the child's isolated return from
that launch. #1162 takes #1161's conclusion, and its completed-prefix
part covers every frozen place `MemberRetained` keeps, a value a child
created and left alive included, selected or not. #1163 takes both
input conclusions. `memberJoinOrder_of` in `JoinOrder.lean` proves that
the six give `MemberJoinOrder`, and `Fixtures/JoinOrderParts.lean` uses
it through `memberJoinTransfers_of`. The fixture's `atOneJoin` supplies
`memberJoinStart`, `memberJoinPaths` and `memberJoinSegments` directly.
The other three parts and `MemberJoinOrder` remain open.

**Each step and each path (#1160).** `JoinPaths.lean` proves
`MemberJoinPaths` from two results of `MemberPlaceFrame.lean`.
`observe_agrees` rebuilds a lookup from the observations below it, by
mutual induction over a value and its parts (`owned_of_shapes`,
`parts_of_shapes`); a root holding a reference or no value is compared
whole. `Progress.observes` is a finish of the walk over every kind of
step. Its relation now keeps observations wherever no write covers the
path, so one walk gives both this and the footprint agreement of #1118.
Every store edit of a step names its place in an access event: a row's
redirected access, a lifecycle write, a creation's root, a release, a
close and an end of life's consume and write. Binding and dropping
activations change membership, which the statement's premise excludes.
A machine one strand reaches alone keeps the walk's invariant
(`JoinPaths.solo_valid`).

**Launch through readiness (#1159).** `JoinStart.lean` uses the birth
of the supplied pause. The argument protecting a pending target from
outside steps in `MemberOrdinaryPlaces.lean` covers the interval from
that birth, so it gives agreement before the launch row too. The paired
row proof in `JoinLaunch.lean` carries lookup equality and transfers
existence to the isolated store. Even a mark left vacant needs a slot.
Only a write to a proper ancestor can change whether it exists. In that
case both rows install the same value above the slot. Binding the
children leaves every target root alone. `JoinAvailable.targets` relates
the actual post-row store to the ready store.

The waiting starter keeps its frames. Each indexed child extends the
launch frame's origin, so the counts from `JoinLaunch` agree throughout
the child's subtree at launch. Until readiness every step under the
starter belongs to a listed branch (`JoinProtection.branchOfStep` in
`JoinAvailable.lean`). By `FrameRecords`, the counts elsewhere under the
starter therefore stay as they were at launch, even with no children.

`Fixtures/JoinHandleProof.lean` walks, in the kernel (`decide +kernel`),
every machine reached from the start whose trace is a prefix of the
committed join's (`prefixWalk_reaches`), and proves `MemberFacts` at the
ready join from that walk. The walk also tests that every step outside
the starter from the outer launch on keeps the frozen root.
`Fixtures/JoinHandlePositions.lean` proves at the actual machines the
starter's paused position, the child's completed position,
`MemberWaiting`, `JoinReady`, `JoinLaunch`, `JoinAvailable`, the
committed `JoinReduced` (through `memberJoinReduce`), and
`JoinReplayInput` and `JoinReplayed` for the child on the starter's
stack. It states the four definitions as they were before #1131 in
`Old`. Every machine of the starter's run alone after its launch that
matches the resumed control selects the frozen object through `r` and
holds a frozen value the committed join does not (`mismatch`), and every
step outside the starter keeps that value (`frozen_outside`), so the old
`MemberJoinTransfers` is contradicted (`old_fails`). Under
`MemberRetained`, `MemberResume` holds at the same join (`resumes`).
This refutes the old statement, not the implication `MemberJoinOrder`.

**The ordinary inputs of a later child (#1161).** The architect chose five
parts for the owner. The first states four statements in `ConcurrencyLemmas.lean` and
proves in `JoinInputs.lean` that they give `MemberJoinInputs`
(`memberJoinInputs_of`); the other four prove one statement each, reading
the others only as premises:

| Item | File | Statement |
| --- | --- | --- |
| #1595 | `JoinChildSources.lean` | `MemberChildSources`: over the whole isolated run of a child from the actual launch, the run keeps the launch's members, an ordinary access is to the child's own storage or to a place the starter's redirects reach, accessed state is held by the starter or born under the child, no cleanup releases held state, no access overlaps a target, no ordinary access is to a sibling's own storage and none outside the child's own storage is under a cell (`ChildSources`); #1644 proves the last four fields with the walk of `JoinChildWalk.lean`. |
| #1596 | `JoinChildLocal.lean` | `MemberChildLocal`: a binding the run accesses outside the child's own storage lies on the starter's side of every context. |
| #1597 | `JoinLaunchInputs.lean` | `MemberJoinLaunchInputs`: the isolated launch `after` agrees with the actual launch at every ordinary access of the child's return outside its copies. |
| #1598 | `JoinSiblingsApart.lean` | `MemberJoinSiblingsApart`: neither the child's argument bindings nor those accesses are under the footprint of a sibling's run from the actual launch (`SiblingApart`). |

The composition inducts over `JoinPrefix`, carrying the remaining entries'
distinctness and the inputs of every child still to replay. At the launch,
`JoinLaunch.stack` gives the child's activation and arguments and #1597
its accesses. Across an earlier sibling, `JoinReplayed.other` keeps a
place that is member storage of the starter (state through #1595's
holding, since the record at `out` keeps `current`'s reach), is not
rooted at the sibling's activation (#1595's sibling roots;
`JoinAvailable.targets` for the arguments), is clear of the targets and
is outside the footprint of the sibling's varied return. That return has
the trace and activations of the sibling's return from the actual launch
(`JoinContribution`), and `stepEvents` reads only the trace, so #1598's
footprint is the one `JoinReplayed.other` asks about.

The research for this division read the following from the sources; none
of it is proved yet. `ObligationsSound` covers every access of any solo
run of a child from `b.start` by the enclosing views, the starter's and
its ancestors' keys included, for whatever key the child is born with.
`MemberSite.Contributions` (`Cell.copyAccess`) keeps every such access
off the targets, so no later child reads a place covering or under an
earlier child's target, and the statement needs no correction; an
accumulated cell's footprint place denotes the cell itself, which
excludes the accumulating case of the pair judgment for an access of the
form `b.starter.reached p` clear of the targets. The writes of a solo run
are classified by `JoinWrites.stepMoves`, its reads not yet. Across a
sibling, every change of activation its run makes is below the sibling
(`PlaceSource.soloActivations` in `MemberPlaceSources.lean`), and
`Access.admitted` admits an access to a state root only where the strand
holds the object, so the holding of a child's accessed state comes from
its admission. At the launch, `Launch.launch` in `JoinLaunch.lean`
publishes, away from the children's activations, only equal lookups and
existence from the actual store after the launch row to `after`, one way;
its private `common` and `orderedLaunch` give the comparison of the two
rows (`Compared`) and `PlaceAgrees` between that store and `after` away
from the children. The isolated pause `n` agrees with `b.before` through
`MemberPosition.control` where `OutsidePreserves` holds from the
starter's birth, which `Ordinary.protect` in
`MemberOrdinaryPlaces.lean` gives from a `Selected` record: its cover
comes from `ObligationsSound` as above, its ordinary root is given and its
holding comes from admission, while its source form and locality are
facts of the child's whole run. #1597's section below says what the launch
lemma needed beyond that one-way statement. What no
lemma states is a fact of the child's whole run: where each access lies,
and that the references the run holds stay within the starter's context.
The second is a condition of the statement and not of the proof: another
context may write its own bindings, and only the rule that a start passes
only values [WAIT-3] keeps them away from the child's reads.

**The launch inputs of a later child (#1597).** `JoinLaunchInputs.lean`
proves `MemberJoinLaunchInputs` (`memberJoinLaunchInputs`) from
`MemberChildSources` and `MemberChildLocal`. At an ordinary access of
child `z` outside its copies the isolated launch `after` and the actual
launch `b.start` must agree in lookup and existence, and the access is at
one of two kinds of place.

* A first binding `(z, 0)` that no copy of the site names. Both launches
  bind the entry's arguments into a fresh activation, so the roots are
  equal (`Launch.launchStart`, its second conclusion). A first binding of
  another child is excluded by `ChildSources.siblings`. A name the launch
  binds for a copy (`copies`) is the child's copy and is not compared.
* Any other place `p`. `Launch.launchStart` reduces agreement of `after`
  with `b.start` at `p` to agreement of the isolated pause `n` with
  `b.before` at every place `p` covers. That agreement is what
  `MemberPosition.control` gives where no step outside the starter's
  subtree writes the place. For a binding the child owns, which the
  starter, a prefix of the child, owns too, `Ordinary.privateBinding`
  says it. Otherwise `Ordinary.protect` does, from a `Selected` record for
  the child's isolated return `u`: the launch's members from
  `ChildSources.members` and the starter's path, the source form from
  `ChildSources.own`, the locality from `MemberChildLocal`, the holding from
  `ChildSources.held`, and the cover from `ObligationsSound`. The cover
  covers only events made inside the child, and `ChildSources.origin`
  (#1598) says every event of the run after the launch is, so
  `JoinSiblingsApart.childCover` gives `EnclosingCover` at `z`, and a
  prefix carries it to the starter. A cover of a place is a cover of every
  place under it (`outside_covered`).

The launch lemma could not give `launchStart` as it stood. Its `Compared`
relation held existence one way only, and it stated nothing of the store
after the launch row against `b.start`. `Compared` is now an equivalence at
a place (`Compared.put` takes the definedness of the access on the left
too), `Installed` carries what the row leaves of the store and each
argument root outside the names the launch adds after an entry's own
(`Batch` and `Installed` take those names as `extra`, which is the copies
at the actual launch and none at the isolated one), and the one-way
`Launch.launch` is kept as a wrapper over `launchAll`. `privateBinding`,
`Selected` and `protect` are no longer private.

No field was added to `ChildSources` for this statement. The cover first
looked like a fact of the child's whole run that `ChildSources` lacked,
since `ObligationsSound` covers only events of origins under the child
and the statement as written named an event with no origin. #1598's
`origin` field supplies that, so the statement and `ChildSources` stand as
#1161 and #1598 left them. #1595 may still extend `MemberJoinLaunchInputs`
to objects the child's subtree creates; whichever merges second adds the
proof that such a state root is absent at both launches.

**Earlier siblings apart from a later child's inputs (#1598).**
`JoinSiblingsApart.lean` proves `MemberJoinSiblingsApart`
(`memberJoinSiblingsApart`) from `MemberChildSources`. A write of sibling
`z'` that overlaps a place of child `z` is excluded by cases. An argument
binding of `z` is `z`'s own storage, which `ChildSources.siblings` keeps
`z'`'s accesses off; a cleanup of `z'` releases only state the starter does
not hold (`kept`), while `z` accesses only held state (`held`); every change
of activation `z'` makes lies below `z'` (`PlaceSource.soloActivations`
along the run), which `z`'s activation is not. Two accesses that lie outside
both members' own storage are covered by the views of the two members
(`ObligationsSound`, taken at the key `JoinAvailable.children` gives, since a
solo run from the launch does not depend on the key that names its position)
and kept apart by `SeparationSound` and `PositionReadsApart` under the site's pair judgment, as
`Ordinary.differentRuns` does for an actual write (`viewsApart`, which
`SoloAccessesApart.lean` also uses); its `permittedPairs`,
`differentRoots`, `sameView` and `notOtherRoot` are no longer private for it.

The statement of `ChildSources` was not enough and gains two fields, both
facts of the child's whole run that `MemberChildSources` has to prove anyway.
`origin`: every event of the run after the launch has an origin under the
child. `ObligationsSound` covers only events of such origins, and `ChildAccess`
named an event with no origin. `cells`: no ordinary access lies under an
original cell of the site. A pair of accumulating accesses of one cell is the
one pair the pair judgment permits to overlap, and the view place of such an
access denotes the cell itself (`SitesFaithfulIn`); `targets` speaks of the
cell as the starter reaches it, which differs from the cell when the starter
redirects it, so it could not exclude the pair. Neither field changes
`MemberJoinSiblingsApart`, `SiblingApart` or `JoinInputs.lean`.

**What #1595 found.** `ChildSources.held` as #1161 first stated it, that
every state object a child's run accesses is held by the starter's statement,
does not hold of a child that creates a shared object. `Objects.create`
appends an access that writes `.state o` to the trace (`create`, `ObjKind.root`
of a shared object), the access follows the launch and is no cleanup, and `o`
is new, so the starter does not hold it. The model expects the case:
`MemberRowPlace` lists the initial write of an object, `ReplayCompared`
compares `.state o` where `z <+: o.1`, and `OwnRoot` calls such storage the
member's own. `Fixtures/ConcurrencyCounterexamples.lean` (`memberCreates`) runs
a site whose first member creates a shared object and returns: the child's
return has an access at the state of an object the starter does not hold (the
old statement is false of it), and every such access names an object the
starter holds or one born under the child that the actual launch does not have
(the corrected statement).

The correction is `held : o ∈ b.starter.reach.holding ∨ (z <+: o.1 ∧
b.start.obj? o = none)`, and `kept` concludes `o ∉ b.starter.reach.holding ∧
(b.start.obj? o = none → z <+: o.1)`. The absence from the launch is what
main's #1598 needs. Its proof read `held` as the starter's holding and `kept` as
'a sibling releases none', so a sibling `z'` that releases an object `z`
created would break it; with the two refinements, `z' <+: o.1` and `z <+: o.1`
cannot both hold for distinct entries, which are equally deep, and only its
release case changed (7 lines). #1164's `JoinStorage.releaseFree` reads only the
first conclusion of `kept` (a write at a held state is no cleanup), so it needed
the projection `.1` and nothing more. Both refinements follow from the solo run's
creation step (`Inv.absent`, and an object that exists at the launch exists
later) and from `ObjectPlaces`'s account of where an object of a run comes
from.

Two more things follow in the same change. `JoinReplayInput.places` asks for
agreement at every access of the return outside the copies, so a later child's
creation write at `.state o` still has to agree at a cut. The replay's `other`
compares only storage the starter holds, so the agreement comes from the
object's absence: `JoinChildrenFresh` (#1599) gives no object `o` at the launch
and at every cut before the child's turn, and the new open statement
`AbsentStateRootsEmpty`, beside `AbsentRootsEmpty` and of the same form, gives
no state root where there is no object. `memberJoinInputs_of` and
`MemberJoinLaunchInputs` (#1597) took both as premises (#1643 proved the
second and #1599 the first, and both premises are gone). `MemberChildLocal`
(#1596) reads only `¬ OwnRoot z root` and does not change.

**What #1595 proved.** In `JoinChildSources.lean` (`ChildRun`): an entry's
strand is new at the launch (`newKey`), so the key of a child's position is the
launch's own (`starts`); the run keeps every member the launch lists
(`members`, from `PlaceSource.soloMembers`); no access of the run overlaps a
target (`targets`, from `MemberSite.Contributions` at the actual copies); every
event the run appends is of the child's strand under an origin the child is a
prefix of (`events`, `origin`, from `PlaceSource.soloEvents`, which reads the
events a solo step appends off its row, release, end of life or drop); and no
ordinary access is to storage another entry of the launch owns (`siblings`:
the cover gives storage the child owns, which equally deep origins cannot
share, or storage no member of the site owns).

The cover needs no field. #1598 gave `JoinSiblingsApart.childCover`:
`ObligationsSound` at the run's last machine applied to an access whose origin
`ChildSources.origin` puts under the child, concluding `EnclosingCover`; its
`coverAt` takes the child's own key from it. #1597's cover by the rows' views
of the launch's taken members below the child is `childCover`'s conclusion
with `members`, so `origin` is its only premise (`JoinLaunchInputs.childCovered`),
and #1164 reads the same lemmas. `ChildRun.siblings` uses `coverAt`.

Main's #1597 proof read `held` as the starter's holding in two places and so did
not cover a child's creation write at `.state o`. It now splits on whether the
state is held: where it is not, `held` gives `z <+: o.1`, and
`JoinInputs.createdAgrees` shows the two launches agree there because neither
has a root for `o`: `JoinChildrenFresh` (#1599, a premise of
`MemberJoinLaunchInputs` and `memberJoinInputs_of` until #1643 removed it) gives no object `o` at the
launch and `after`, and `AbsentStateRootsEmpty` gives no state root where there
is no object. `JoinInputs.cuts` uses the same lemma at a later cut.

**What #1644 proved.** `JoinChildWalk.lean` (`ChildWalk`, about 1,000
lines) walks the child's run alone from the actual launch with the child's
reach fixed, and `JoinChildSources.lean` proves `own`, `held`, `kept` and
`cells` from it and composes `memberChildSources`; the theorem table marks
`MemberChildSources` proved. The walk splits a step with #1600's `stepSplit`
and `rowSplit`, reads the controls from the two shared splits, and treats the
steps the child owes itself, with the lifecycle and trace lemmas of
`ChildQueue.lean`; `ChildLocal.walk` (#1596) is not extended but read at
every machine of the run for `Ordinary.State`. Its invariant (`Walk`):
- each event after the launch is no access, an access at a place the child's
  redirects give whose object state the child's reach holds (`Good`), the
  creation write of the root of an object of the child's subtree that the
  launch does not have, or the release of an object's root right after the
  child ended the object's life (`Released`, which `released_at` shows is the
  machine's cleanup, `objectReleaseAt`, through #1600's
  `ChildEvents.objectReleaseAt_of` and `cleanup_life`);
- the child's record keeps its reach and member flag, and owes releases `Good`
  admits as consumptions, ends of life that receive nothing and drops, but a
  cleanup release at the head (`Queue`);
- each object the reach holds is alive (`liveAt` at the launch, `liveStep`
  across a step). Both take the liveness of the objects statements hold
  (`HeldLive.All`) as an argument, since `Ordinary.State` does not carry it.
  `State.support` finds the statement that holds the object,
  `HeldLive.heldCounted` gives the object a handle, and
  `HeldLive.keepCounted` keeps an object with a handle alive across the step.

The child's record at the launch comes from `Launch.childRecord`
(`JoinLaunch.lean`, beside `Launch.childStart`): it runs, owes nothing, is a
member, holds no statement, reaches the starter's holding through `within`,
and its redirects are the site's cells to its copies ahead of the starter's
redirects. A control that does not wait and ends no atomic statement keeps the
reach (`controlSourced`, from `controlEvents` and `controlOwes`); a return that would discard results needing release
stops a member; a creation's identity `(f.origin, creations)` names no object
of the launch (`absentAt`, from `ObjectPlaces.Valid.bound`). Then `own` splits
the redirects at the copies (`redirect_split`, `ownOf`), `held` reads `Good` or
the creation, `kept` is `Ordinary.notCleanup` with the reach's objects alive at
the end and `ObjectPlaces.solo` (now public) for an object the launch does not
have, and `cells` is `Ordinary.redirectedAway` (now public, with
`originalCell`) at the cell's own redirect.

`ChildSources.cells` now requires the access to be outside the child's own
storage, as its one reader, `JoinSiblingsApart.pairApart`, uses it only there.
The walk does not exclude a creation write of `⟨.state o, []⟩` lying under a
cell that names the state of an object the launch does not have.

**Replay in entry order (#1163).** `JoinSegments.lean` proves
`MemberJoinSegments` by induction over the remaining entries. At each cut
(`ReplayCut`) the starter runs the remaining children's frames above the
continuation, the counts are the actual ones under each replayed child and
the launch's elsewhere, and each target exists and holds a legal start. The
next child starts from the actual launch store with each copy set to what
its target holds at the cut (`copyStore`), a start `CopyStarts` admits. The
two starts differ only at the child's copies, so the agreement of #1161 and
#1162 with `b.start.store` moves to the varied start once. It is read at
the accesses of the varied return, whose trace and object records
`Contributions` equates with the actual return's. `MemberJoinReplay` gives
the stack side. Each link of `JoinPrefix.extend` follows from the
contribution's `Leaves` by rewriting: the actual start is the identity or
absence, the varied start the target at the cut, the actual return's copy
the copy at the ready join, and the varied return's copy the target after
the replay.

A target's existence at the next cut needs one more conclusion of the
replay, `JoinReplayed.present`: each target exists after the return where
the child's copy exists at the varied return. `memberJoinReplay_of` reads
it from the storage relation at the return (`ReplayStorage.copies`, a
`PlaceProjects`), so `MemberReplayStorage` is unchanged. The copy exists
because the child's first activation does. A self-tail transfer from the
first frame would drop it, but `Contributions` excludes that for a
completed child at a site that lists a cell (`firstKept`), and
`StepsFaithful.firstFrame` keeps such a transfer out of every member PAR-1
lets overlap (#1613, below). Started instead
from a value at every copy, an operation's identity or a mark's constant,
the child leaves a value at each copy (`Family.Leaves`). A binding holds a
value only while its activation exists (`FrameStep.Inv.bound`, carried
along any path by `FrameStep.inv_reaches`), and the two returns have the
same activations. `JoinProtection.waitingRecord` and
`Launch.launchRecord` give the member flag and the result binding of the
waiting and the launched starter, which `MemberControl` reads.

**Other protected places after the replay (#1164).** `JoinStorage.lean`
proves `MemberJoinStorage`. Checking it first showed the machine wrong. In
`tailMembers` (`Fixtures/MemberSteps.lean`) each inner child transfers
from its first frame to a new activation `(z, 1)` and returns. The last
return, having no caller, left `(z, 1)` and its bindings in the store, and
the join drops only `(z, 0)`, while the same return on the starter's stack
ends `(z, 1)` (`proof` run
[50626149326](https://github.com/Ming-Research/Whitefoot/actions/runs/50626149326)
on commit f76157282). The statement compares existence at every binding
`MemberRetained` keeps, so it was false there. Nothing reads the
activation again and it holds nothing to release, so no observable
behavior differed, but EXEC-2 ends every activation other than the first in
the step that ends it. `Machine.lastReturn` in `Interpreter.lean` now ends
the running activation with its `activationEnd` events at a strand's last
return with no caller, outside the discarded-result branch, when that
activation is not the strand's first. Three guards in
`Fixtures/MemberSteps.lean` check that no `(z, 1)` remains after the
actual join of `tailMembers`, nor after the join of a started context that
transfers and returns, and that each inner member of `tailMembers` run
alone to completion holds no activation `(z, n)` with `n ≥ 1`; all three
failed without the correction (run
[50629887577](https://github.com/Ming-Research/Whitefoot/actions/runs/50629887577)
on commit 4df63f043). The merged proofs that read a last return were
repaired. The first activation's two departures from EXEC-2, its end at a
transfer from the first frame and a last return whose result release has
work and no destination (O5352, O5353), were left to #1613; nothing the proof
adds depends on whether `(z, 0)` has ended. #1613 settles both (below).

The replay statements gained two facts, both open statements of #1165 to
#1170. The completed branch of `ReplayAt.child` and `JoinReplayed.isolated`
say that the child's isolated return keeps no activation of its subtree
other than `(z, 0)`, and `JoinReplayed.entry` that the cut holds none other
either. `ReplayStorage.observed` and `JoinReplayed.observed` say that the
cut and the stack side observe alike an ordinary place no target covers,
outside the bindings of `(z, 0)`, where no program write of the child's
isolated run covers it and that run neither begins nor ends its binding's
activation. Without it nothing fixes the shape of a record a child writes
only inside, as two children writing `r.0` and `r.1` do: `other` speaks
only of places no write overlaps or some write covers. Every strict
ancestor of a target is such a record. As `Place.overlaps p q` is
`p.covers q || q.covers p`, the condition on the targets is that none
covers the place.

A child's isolated write and a sibling's actual write to the same record
are separated by the permission only through the isolated write's
`AccessCovered`, and the merged argument (`differentRuns`) takes that as a
hypothesis of a running member. For a completed child it follows from
`ChildSources.origin`, which #1598 added (every event of the isolated run
after the launch is made inside the child), and `ObligationsSound`
(`JoinSiblingsApart.coverAt`), so `MemberJoinStorage` takes
`MemberChildSources` (#1595) as its one new premise.

The proof compares observations path by path under the place
(`PlaceFrame.observe_agrees`). A path at a binding of an activation in a
child's subtree exists on neither side: the join drops `(z, 0)`, the
child's position carries `isolated` to the actual join, and the replay
ends the rest (`JoinStorage.cuts`). A path at or under a target lies under
targets that agree and exist on both sides, at the join by the
observations of the target's strict ancestors (`JoinReduce.observes`) and
after the replay by `JoinReplayed.present`. Any other path the replay
keeps across a child none of whose writes covers it (`observed`) and takes
from the child across one that does (`other`, `JoinStorage.iso`). On the
actual side the last such child's position compares the path, its covered
write leaving no sibling's write overlapping it
(`JoinProtection.outsideChild`). With no such child, either one child's
actual write covers the path, and that child's run alone keeps the
launch's observation there, or no write below the starter does; either way
the launch's observation reaches the join (`keptSinceLaunch`), and the two
launches agree there (`Launch.launchStart`).

**What #1162 found.** As #1131 stated it, the second half of
`MemberJoinObjects` could not be proved for a frozen object that a child
creates and leaves alive at its return. The completed prefix
`JoinPrefix … ids [] u` knows each child's replay only through
`JoinReplayed`. For an object's root `JoinReplayed` spoke only through
`other`, which needs `MemberStorage out t p`. For a frozen root that is a
selection from the starter's frames. Nothing gave the record or the root at
the return of an object born in the child's subtree that the starter does
not select. One inferred case, not checked in Lean: the starter passes on a
reference to a place outside its own frames, the child writes the new
handle there, and no binding of the starter's frames still covers that
place.

The replay already holds what is missing. `memberJoinReplay_of` ends at a
position `ReplayAt … v out` whose `ReplayStorage` keeps three relations.
`fresh` gives the same record for each object of the child's subtree.
`untouched` gives agreement with the cut off the child's footprint, and
`written` agreement with the child's own return under its program writes.
All three hold at every root `ReplayCompared` covers, and for a frozen value
that is one of the child's subtree. #1162 therefore hands them on as
`JoinReplayed.born`, `untouched` and `written`, for frozen values and words.
The five statements of the replay stay as they were. This is not the
comparison of older frozen roots by lifetime that the architect rejected
for `JoinReplayed.other` (decision
solo-prefixes-keep-handles-live-and-counted). The new fields compare only
the roots the replay compares already, and an older frozen value still
takes `FrozenRootKept`. `Fixtures/JoinHandlePositions.lean` supplies the
three fields at the inner join of `JoinHandle`, where no object is born
under the child.

The architect chose five parts for the owner. #1162 itself makes the
correction, states the other four parts in `ConcurrencyLemmas.lean` and
proves in `ConcurrencyProof/JoinObjects.lean` that they give
`MemberJoinObjects` (`memberJoinObjects_of`). The second half splits on
the root, since a place that is not ordinary lies under a frozen value or a
word. Each part reads the others only through their statements as premises,
and #1604 applies `memberJoinObjects_of` to their proofs once all four have
merged.

| Part | Item | Statements | File |
| --- | --- | --- | --- |
| 2 | #1599 | `ObjectRootSteps`: how one step can change an object's record, frozen root and word, its creation, death and the later release of its root, and a claim. `AbsentRootsEmpty`: an object with no record has empty roots on actual paths and on a member's run alone. `JoinChildrenFresh`: no object of a child's subtree exists at the launch or at a cut before its turn | `ObjectRoots.lean` |
| 3 | #1600 | `JoinObjectInputsHold`: the frozen and word inputs of the next child at a cut | `JoinObjectInputs.lean` |
| 4 | #1601 | `JoinFrozenAgree`: the frozen values after the last child, older ones and those a child created; reads the event facts of #1640 | `JoinFrozen.lean` |
| 5 | #1602, #1639 | `JoinWordsAgree`: the words after the last child that neither execution has recorded dead. #1602 corrects the comparison of words and the replay's return, #1639 proves it | `JoinWords.lean` |

**What #1599 proved.** The three statements stand as #1162 wrote them.
`MemberObjectPlaces.lean` already held a one-step law of an object's record
and its frozen and word roots (`Change`, under `Valid`) for every kind of
step and for a path under any inputs. #1599 makes that law public and adds
to it three conclusions the other statements need: an object with no record
keeps empty roots, the step that gives an object its record has its creation
among its events, and a word root that changes under a live object does so by
a write of the step. `ObjectRootSteps` and `AbsentRootsEmpty` follow from the
law. `JoinChildrenFresh` rests on the origin of a created object being
reserved, which `FrameStep.Inv` and `Change.born` give. At the launch the
starter's origin has not started the children, so no object of their subtrees
exists. At the first cut the isolated run has the starter's counts, and the
step that begins the launch takes place under an origin the child's id does not
extend. Each later replay takes steps only under its own child's origin, and
two children of one launch have origins of one length that differ.

**What #1600 found and proved.** Part 3 as #1162 stated it, `JoinObjectInput`,
asks the cut to agree with the actual launch at every frozen value the
child's isolated return reads. For a value older than the child's subtree the
agreement follows from `FrozenRootKept`, which needs the object to live at the
cut. The statement's premises do not give that. The child may move a handle
from its arguments into a binding of its own and read through the binding, and
no premise names the source of that handle at the cut. Proving it at the cut
would trace the origin of every handle along the child's whole run, a second
handle-counting proof of about 1,500 to 2,500 lines that may also need a
premise on the initial value of accumulated cells. No counterexample was
found, and the statement is believed true. The owner chose to require the
agreement only where the replay lives to read the object
(`LivesInReplay`: the starter's run alone from the cut, under the child's
origin, reaches a machine where the object lives), so that the replay's own
handle check supplies the liveness at the step that reads it.

The correction is one added hypothesis on `JoinObjectInput` (which now takes
`c`, `env` and `z`) and on `JoinReplayInput.places`: for a frozen root of an
object that exists at the launch, `LivesInReplay`. A frozen value born in the
child's subtree and every word keep their unconditional agreement.
`JoinSegments.lean` and `Fixtures/JoinHandlePositions.lean` pass the
hypothesis through.

`joinObjectInputsHold` proves the statement. The accesses of the child's run
alone from its actual launch, other than the consumption by which an object's
release takes its root (`Machine.objectReleaseAt`), are of an object born in
its subtree or a read of a frozen value that lives at the machine of the run
that reads it (`ChildEvents.childObjectEvents`, `ChildObjectEvents.lean`). A
step of the run is a step the child owes or a row of its own whose control does
not wait, and a row's accesses are admitted at their roots. The facts that
carry the classification along the run are public lemmas for the later replay
proofs: the shape of the child's queue (`Shape`, `ChildQueue.lean`: a release
of an object's root stands at the head of the queue right after the end of
life that queued it, and a row queues no other), and what a control and the
steps a strand owes append (`ChildEventsFine.lean`, `ChildEventsControl.lean`,
`ChildQueue.lean`).
The composition then splits on the object's origin:

- Born under the child: absent at the launch and at the cut
  (`JoinChildrenFresh`), so both roots are empty (`AbsentRootsEmpty`).
- Older, read where it lives: it exists at the launch, since a read at a
  machine of the child's run where it lives of an object absent at the launch
  would make the child's origin a prefix of it. `LivesInReplay` then gives
  that it lives at the cut, because an object born along the replay's steps
  has an origin under the child's. If it existed when the starter was born,
  `FrozenRootKept` keeps its root from there to the launch and to the cut.
  Otherwise the starter's own run made it, which gives the starter's origin as
  a prefix, the creation counts at the pause agree, and the pause's control
  compares the actual and the isolated roots; `FrozenRootKept` carries the
  actual root from the pause to the launch and the isolated root from the pause
  to the cut.

`ObjectRootSteps`, `AbsentRootsEmpty` and `JoinChildrenFresh` are read as the
premises the statement lists; #1599 has proved them on main.

**What #1640 proved.** #1601 reads event facts the one-step law did not
state. They are public lemmas in `ObjectEvents.lean`, for machines an
execution reaches and for paths from them under any inputs, and the shared
statements are unchanged.

- `noBirth`, `life_iff_index`: `Valid` gains `unborn`, the converse of `bound`
  (an object with no record has an index at or above its origin's creation
  count), so an object has a record exactly when its index is below the
  count. An origin that created nothing in a stretch gave no object its record
  there.
- `launchKeeps` (`launchStep`, in `MemberObjectPlaces.lean`): the step that
  reaches an overlap site, whose row gives an overlap control, changes no
  object's life and no origin's creation count.
- `frozenEvents`: while an object is not dead, every access at its frozen
  root that is not a read is the write of the whole root that creates it
  (`Change.frozen`, from `Action.tail`, `Log` and `rowReads`), and the object
  had no record at the start of the window. For this a trace event is
  `NoWrite` at a root only when it is no write, and a consume only where the
  object is dead (`Log` and `Quiet` carry that lifetime as a parameter); a row
  only reads a frozen root (`rowReads`, from the admission rule); the creation
  step says its events write the whole root (`Creates`, in `Action.tail`).
- `tracePrefix` (`Change.extension`): the trace of a machine is a prefix of
  the trace of every machine reached from it, under either inputs.

**What #1601 proved.** `joinFrozenAgree` proves `JoinFrozenAgree` in
`JoinFrozen.lean` from the premises as they stand and the lemmas of #1599
and #1640. For a frozen value `o` that neither run has recorded dead, the
actual machine after the join reduction (`next`) and the replayed machine
(`u`) agree at a place `p` under `o`'s root. The proof walks one chain of
`PlaceAgrees` at `p`, from `next` to the machine at the join (`m`), through
the isolated machines, to `u`. `PlaceAgrees` is symmetric and transitive; a
frozen root decides it at every place under the root (`agreesRoot`). The
reduction's cells are not at a frozen root, since the reduction writes them
and a frozen root admits only reads, so `JoinReduced.unchanged` gives the
first link. The creating origin `o.1` sorts `o` into three cases:

- A child `z` of the join with `z <+: o.1` (`childBorn`). The child's own
  position carries `m` to the child's return `uz` at `p`
  (`MemberPosition.control`), and the root of `uz` is the root of the replay's
  machine `v` after the child (`JoinContribution`). Then the replay's relation
  carries `v` to the machine `out` after it. If a window event of the child
  writes the root, `frozenEvents` makes it the creation write of the whole
  root, which is a write and not a release, so `JoinReplayed.written` gives
  the agreement. If none does, the root is the empty root of the cut
  (`JoinChildrenFresh` and `AbsentRootsEmpty`, with the root kept along the
  child's window by `rootStable`, which #1601 stated as `frozenStable` for
  frozen roots only and #1639 generalized in place) and
  `JoinReplayed.untouched` gives the
  agreement. Later children take no step under `o.1`, so the root stays (an
  earlier child's object is kept by `FrozenRootKept`, a later one is absent).
- An origin under the starter `y` and under no child (`middleCase`). The
  creation counts of the launch (`launchKeeps`, `JoinLaunch.counts`,
  `JoinStarted.outside`) and `noBirth` say whether `o` has a record at the
  launch. If it has none, it has none at `m`, in `n` and on the replay, and
  every root is empty (`AbsentRootsEmpty`). If it has one, both runs keep its
  root (`FrozenRootKept`) and the pause's control compares the two launches.
- An origin outside the starter (`outsideCase`). Steps outside the starter
  preserve the place by the statement's `OutsidePreserves`, and a step inside
  it cannot change the root of an object it did not create (`keepStep`, from
  `ObjectRootSteps`), on the actual run and on the replay alike.

No shared statement changes, and neither `ObjectEvents.lean` nor
`MemberObjectPlaces.lean` does.

A member's isolated word read or claim needs a word private to that
member (`SoloRow`, `Machine.privateWord`, whose `handlesConfined` requires
the child's origin to be a prefix of the word's). So in part 3 every word a
child reads or claims was born in its subtree. That object is absent at the
launch and at the cut, and its root is empty on both sides. A frozen value
the child reads is either born in its subtree, with the same two empty
roots, or older than the child's subtree; the second needs the object to
live at the cut (**What #1600 proved**, below).

**What #1643 proved.** `AbsentStateRootsEmpty`, the state-root half #1595
stated beside `AbsentRootsEmpty`, is `absentStateRootsEmpty` in
`ObjectRoots.lean`: an object with no record has no state root, at every
machine an execution passes through and on a member's run alone. An access to
a shared object's state is admitted only under an object a strand holds
(`Access.admitted`), a strand holds an object only from the step at which the
guard of a statement it has begun takes effect, and it begins a statement
only on an object that has a record (`beginStatement`); a member reaches its
starter's object (`within`) only from the starter's holding. So while an
object has no record no strand holds it, reaches it or has begun a statement
on it, and the only step that writes its state root is the creation that gives
the object its record. The proof follows #1599's for the frozen root and the
word, and no object was found whose state root a step writes while it has no
record, so no counterexample was built.

The one-step law of `MemberObjectPlaces.lean` cannot follow the state root of
an object that exists beside the frozen root and the word: a row writes a held
object's state legitimately, so `StepLaw` would be false for it. The law's
statements (`Target`, `Valid`, `Change`, `StepLaw`, `stepLaw`, `stepSplit`,
`along`) are therefore unchanged, and the lemmas under them follow a wider root
(`RootTarget`: the frozen root, the word, or the state) for a machine that is
`ValidAny`, which `Valid` extends with the frozen root or word. A strand's
facts (`Thread`) gain `HeldAway`: while the state root's object has no record
the strand holds it nowhere (`holding`, `within`, the object of a begun
statement). Each place that admits a write takes `Away`, that the objects it is
admitted under exclude the object, which `HeldAway` gives at every strand
step; the control that begins a statement, the guard that takes effect, the
start of members and the host's production are the places `HeldAway` is kept
rather than carried over unchanged. `stateStepLaw` is the one-step law at a state root of an
object with no record. `ObjectRoots.stateAlong` carries the invariant
`StateInv` along a path: the frozen root's validity, which keeps a record from
disappearing, and, while there is no record, the state root's validity and
emptiness.

`MemberJoinLaunchInputs`, `memberJoinLaunchInputs`, `memberJoinInputs_of`,
`JoinInputs.cuts` and `JoinInputs.createdAgrees` no longer take
`AbsentStateRootsEmpty` and `JoinChildrenFresh`; they use the theorems, so
`JoinInputs.lean` imports `ObjectRoots.lean`. `memberJoinObjects_of`
(`JoinObjects.lean`) and `JoinObjectInputsHold` still take `ObjectRootSteps`,
`AbsentRootsEmpty` and `JoinChildrenFresh`, now proved, as premises; the items
that compose them can drop those the same way.

**What #1602 found.** Part 5 had an open question: whether a word born in a
child and handed up to the starter, or an older word private to the starter
whose life the actual execution ends, is a counterexample to `JoinWordsAgree`.
Reading the definitions found none, and the specification needs no change: a
word root changes only by creation, by a claim of a step that holds the word
private, or by the release after its object's end of life
(`ObjectRootSteps`). No fixture of a counterexample was built. The statement
could not be proved as written, for three reasons:

- Before the children, the actual execution and the isolated one are linked
  only at the starter's pause (`MemberPosition.control`), and there a word
  compared needed `MemberStorage`: private to the starter in the isolated
  machine at that moment. The statement has the word private only after the
  last child. The step from the end back to the pause would need the starter's
  whole history from its birth.
- Liveness of the object on the actual side did not follow: `MemberRetained`
  checked a word's life only on the isolated side, and the origin counts that
  `MemberPosition` and `JoinReplayed` carry are creation counters, not handle
  counts.
- `JoinReplayed` did not say that the replay of one child leaves alone the
  words it does not own. `untouched` is stated for the roots `ReplayCompared`
  covers, which for a word include every live one, but only off the child's
  footprint, and nothing excluded a claim by the child's steps on an older word.

#1602 therefore compares a word by lifetime, as a frozen value, in
`MemberRetained` (its lifetime predicate is now `ObjectRetained`, for both), and
adds `words` to `ReplayStorage` and `JoinReplayed`: a word not born in the
child's subtree that the replay has not recorded dead is as at the cut, since
the child claims only words born in its own subtree. The proof of
`JoinWordsAgree` (#1639) follows the frozen values' (#1601) in its chain of
`PlaceAgrees` and its case on the creating origin, and differs where a word
changes by a claim (**What #1639 proved**). `MemberStorage`
still states what the isolated step needs (`MemberNeeds`), so the proofs of
the ordinary and object needs change only in their conclusion's name and in
one more case of `retained_back`, `agrees` and the handle induction.

**What #1639 proved.** `joinWordsAgree` proves `JoinWordsAgree` in
`JoinWords.lean` from the premises as they stand, and no shared statement
changes. For a word `o` that neither run has recorded dead, the actual machine
after the join reduction (`next`) and the replayed machine (`u`) agree at a
place `p` under `o`'s root, along the same chain of `PlaceAgrees` as the frozen
values' proof. The reduction's cells are at no frozen root and no word
(`cellRoot`), so `JoinReduced.unchanged` gives the first link. No
counterexample was found. A step below the starter between the launch and the
join changes the root of a word only by creating it or by claiming it, and a
claim is a shared access, which an unbarred member can make only of a cell
private to it (`wordClaim`, from `SitesFaithfulIn.wordPrivate` and the
unbarred view of the child's site; `branchOfStep` gives the child). So such a
step changes the root only if a child of the launch is a prefix of `o.1`
(`insideKeep`). The creating origin sorts `o` into two cases, and the
case on the starter's own subtree that the frozen values' proof needs
(`middleCase`) is not needed, since no count argument is made:

- A child `z` of the join with `z <+: o.1` (`wordChild`). The child's own
  position carries `m` to the child's return `uz` at `p`
  (`MemberPosition.control`), for which the steps outside `z` between the
  launch and the join preserve the place: those outside the starter by the
  statement's `OutsidePreserves`, and those of a sibling by `insideKeep`, since
  two children of one launch are not prefixes of one origin (`sameGeneration`).
  The root of `uz` is the root of the replay's machine `v` after the child
  (`JoinContribution`), and the replay's relation carries `v` to the machine
  `out` after it. A frozen root admits only reads besides its creation, but a
  claim can write a part of a word, so the events of the child's window do not
  alone say which relation applies. `Change.word`, a new field of the one-step
  law, says that at a word root that holds nothing, every access that is not a
  read is the write of the whole root that creates the object (no row reads,
  claims or consumes an empty root: `rowNone`), and `wordFrom` carries it
  along the window. So either an event writes the whole root, which is a write
  and not a release, and `JoinReplayed.written` gives the agreement; or no
  event writes or consumes any part of it, the root is the empty root of the cut
  (`JoinChildrenFresh` and `AbsentRootsEmpty`, kept along the window by
  `rootStable`) and `JoinReplayed.untouched` gives the agreement. Each later
  child leaves the word as it was (`JoinReplayed.words`).
- Any other word (`wordOlder`). No step below the starter between the launch and
  the join changes its root (`olderActual`, `insideKeep`), the pause's control
  compares `b.before` with the isolated pause, `Launch.launchStart` carries the
  agreement over the launch row of both runs, and each replay keeps the word
  (`isolatedOlder`, from `JoinReplayed.words`).

`RowUse.shared` (a row's access at a word is a read or a claim, `rowShared`)
gives the shared access `wordClaim` reads. The event fact `wordFrom` is stated in
`JoinWords.lean`, not in `ObjectEvents.lean`, because it reads `rootStable`, which
`JoinFrozen.lean` (that imports `ObjectEvents.lean`) states for any root.
The proofs of #1601 generalized for words are `retained_obj`, `rootStable`,
`cellRoot`, `starterRoot`, `apart_of` and `agrees_of_root`.

**One child on the starter's stack (#1165).** The architect chose
six parts for the owner, and then a seventh, #1169's correction of the
position, which merges before the cleanup proof. The first (#1130) keeps the counterexample
in section 4, extends stored-handle liveness and counting to solo
prefixes from actual births (`MemberFacts.soloHandles`), proves
`FrozenRootKept` and states the five parts below in
`ConcurrencyLemmas.lean`. `memberJoinReplay_of` in
`ConcurrencyProof/JoinReplay.lean` proves `MemberJoinReplay` from
those five statements. The implication is checked, and all five are proved,
by #1166, #1167 (with #1615), #1168, #1614 (with #1679) and #1170, on #1130
and on the position as #1169 corrects it. No theorem applies
`memberJoinReplay_of` to them yet, so `MemberJoinReplay` stays open in
`theorems.txt`.

`ReplayGiven` fixes all the inputs of one application, including the
supplied `JoinLaunch`, the varied child return, the starter's current
machine and the exact remaining frames. A position, `ReplayAt`, pairs
a machine `u` at a prefix of the varied execution with a machine `w`
on the starter's path from `q`, which each statement takes apart so
that a step extends it. It retains the prefix and the rest of the
varied execution, so that an access by the next row can be located in
the completed trace for `JoinReplayInput.places`, and keeps the
following evidence.

* While the child runs (`ReplayRunning`) its frames sit above the
  fixed suffix on the starter, which keeps the rest of its record but
  the mode, the queue, the held object and the steps. The two queues
  agree but for the cleanup of objects older than the replay
  (`Pending.replayed`). Once the child has returned
  (`ReplayReturned`) the starter is at the suffix with its record on
  entry, and the first activation and its bindings are gone. The
  origin counts are the child's for its subtree and as on entry
  elsewhere.
* `ReplayStorage` projects each copy to its reached target
  (`PlaceProjects`) and each later program access of the varied
  execution to the starter's store. A compared place the child has
  not changed is as on entry, and one under a program write of the
  child agrees in both, so a changed field can leave a sibling's slot
  available without preserving the whole record.
* `ReplayCompared` leaves out an older frozen value, whose root
  `FrozenRootKept` keeps, and an older object's state or word, whose
  cleanup can come at different steps in the two executions. Only
  objects born in the child's subtree have a lifetime record, the same
  in both from creation through cleanup, with the same walk
  (`ReplayStorage.fresh`). On each side no root of an older object but
  the held state holds a handle of one (`OlderRootsApart`,
  `ReplayStorage.older`).

| Item | Statement | Evidence it supplies |
| --- | --- | --- |
| #1166 | `MemberReplayEntry` | Initialize the position using the two given launches and the earlier-sibling path. Supply identity, freshness, holding and birth facts. Use #1127's correspondence already in `JoinLaunch`. |
| #1167 | `MemberReplayAccess` | For a step of the running child that owes nothing, give the starter's step beside it, the starter's row reaching each operand at the target in place of the copy, with the child's control, and keep the storage relation through the control's destinations, releases and creations. It may take `FrozenRootKept`, with `liveRoot` from `HandleSources` on the starter's side. |
| #1168 | `MemberReplayControl` | Given `FrozenRootKept` and the access and cleanup statements, advance one varied step to a new position by a finite starter segment. Handle calls, nested in-order entries, origin-indexed effects and both kinds of return. |
| #1614 | `MemberReplayCleanup` | Supply the pending-step transfer and the lifetime facts of objects born during the replay. Allow finite unmatched cleanup of older objects on either side: the starter's ends after finitely many steps, and the child's needs no starter step. Carry no lifetime agreement for older objects. |
| #1170 | `MemberReplayStorage` | From the completed position recover the copy values and both other-storage clauses at that endpoint. It takes `FrozenRootKept` as a premise, liveness at the endpoint from `MemberFacts.soloHandles` on the starter's solo path from its birth, and the selection through `Store.handleAtRoot`. Proved in `ConcurrencyProof/ReplayStorage.lean` (`memberReplayStorage`). An older object's frozen value or word is compared only where no ordinary write of the child reaches it; `ChildWrites.olderWrites` (`ReplayChildWrites.lean`) proves none does from the classification of the child's accesses at frozen values and words that `ChildEvents.childObjectEvents` (`ChildObjectEvents.lean`, #1600) proves over the child's run alone: such an access is of an object born in the child's subtree, a read of a frozen value that lives, or the machine's release (`Machine.objectReleaseAt`); a write is no read. (`olderWrites` first carried a walk of its own, which #1650 removed.) |

`memberJoinReplay_of` initializes the position with #1166 and inducts
over the finite `StepsAlone` derivation in
`JoinReplayInput.isolated`. It gives #1168 `frozenRootKept` and the
statements of #1167 and #1614 as premises. At each step it passes the
position to #1168, appends the segment to the starter's path and
continues at its endpoint. Cleanup owed only by the isolated child may
correspond to an empty segment, and each starter step in a segment has
the child's origin prefix. In the reflexive case the given completion
selects `ReplayReturned`, which gives the continuation, activations and
bindings, and the position gives the counts. #1170 at the same machine
gives the targets and both storage clauses of `JoinReplayed`. This
fixes one birth, one path for all cells and one endpoint for every
clause.

**The cleanup statement (#1169).** Reading `MemberReplayCleanup`
against the machine, over the position as #1130 stated it, gives four
findings. They come from the definitions; no Lean proof checks them
yet.

* Every step the starter takes in the statement is defined by
  `ObligationsSound` for the starter. That covers each step of its
  leading old cleanup and the step beside a step the child owes. The
  starter is a taken member. Its machines lie on its solo path from
  its birth: `MemberPosition.alone`, `ReplayGiven.first`,
  `JoinReplayInput.earlier`, then the given path. A pending step is
  either defined or stuck (`pendingStep`), so no storage fact is
  needed. In particular the starter's `(z, 0)` holds no copies,
  because the in-order launch binds only the arguments
  (`inOrderMembers`).
* The starter's old cleanup ends. An end of life ends a live object's
  life. A release of an old object's root changes no life and queues
  only ends of life. So the pair (live objects, releases the starter
  owes) decreases lexicographically.
* That position lacked two facts. (1) The end of life of an object born
  in the child's subtree queues the release of its root, with the walk
  its creation gave (`endOfLife`, `Machine.walk?`). Both queues keep
  that release. So the filtered queues agree only if the two walks do,
  but `ReplayStorage.fresh` compared only `Obj` records, which hold
  no walk. (2) A release of an old object's root on one side alone ends
  the handles its value holds. That keeps `ReplayStorage.fresh` only
  if the value holds no handle of an object born in the subtree. On
  the child's side this follows from the isolated run from the actual
  copies. `MemberSite.Contributions` pairs that run with the varied
  one (equal objects and trace, and equal places outside the
  subtree's bindings), and there `SoloRow` confines claims to words of
  the subtree. On the starter's side the position says nothing about
  an old word that the child's own cleanup consumed: `untouched`
  covers only places outside the child's footprint, and the starter's
  own `SoloRow` admits claims on any word private to the starter.
  Both facts hold of the pairs the replay builds but not of every pair
  that position admitted. A proof of the statement as written would have
  to rebuild the replay's history.
* `ReplayStorage.copies` fails after the child drops `(z, 0)` while
  the site has cells, since the copies are bindings of `(z, 0)`. The
  pair is excluded rather than kept. The child completes at `v` and
  its copies there hold nothing. For any cell, some copy start makes
  `Family.Leaves` false: an operation needs a value at the end, and
  for a mark take the start that holds its constant. So
  `MemberSite.Contributions` fails, and with it `MemberFacts.sites`.
  The argument needs two more facts: a dropped activation is never
  begun again, and a root exists only for an existing activation
  (`RootsExist`, which the private `Valid` of `JoinLaunch.lean`
  keeps). Observation 5352 records the machine's loss of the copies.

The position now holds both facts. `ReplayStorage.fresh` also
equates `Machine.walk?` for the subtree's objects, and
`ReplayStorage.older` requires `OlderRootsApart` of both stores: no
root of an object older than the replay holds a handle of an object
born in the subtree, the state of an object held by the statement
around the site excepted. #1166 gives both at entry, where the subtree
has no objects. #1167 keeps them through rows, whose writes reach an
old root only at the held state. #1168 passes them on, and #1170 does
not read them. #1614 proves the cleanup statement on this position,
along the route of the other findings above, and #1679 its paired release.

**What #1614 proves (`ConcurrencyProof/ReplayCleanup.lean`).**
`memberReplayCleanup_of` proves `MemberReplayCleanup` from
`MemberReplayRelease` (first checked complete at commit dc045f9c1, proof
run 50834950067), which states one case: the child's release
of a place that is no older object's cleanup, beside the starter's release
of the place it stands for (`Pending.onStack`).
* The starter's leading cleanup of older objects ends (`leading`). Weigh
  each object by its handles plus two while it lives and zero once dead,
  and add the length of the starter's queue. An end of life lowers the
  object's weight by at least two and queues one release. A release lowers
  the queue by one, and each handle it ends lowers its object's weight, by
  at least as much as the ends of life it queues add to the queue.
* The child's cleanup of an older object needs no step of the starter
  (`alone`).
* The paired drop and the paired end of life of an object born in the
  subtree keep every `ReplayStorage` field and the filtered queues
  (`matched`). A drop of the child's first activation happens only where
  the site has no cell: a dropped activation is not begun again
  (`FrameStep.Rel.numbered`), and the run from varied copies ends with
  that activation when there is a cell.

**What #1679 proves (`ConcurrencyProof/ReplayRelease.lean`).**
`memberReplayRelease` proves `MemberReplayRelease` with no premise, and
`memberReplayCleanup` follows from it (first checked complete at commit
901631fc3, proof run 51045965211). The child's place and the place it
stands for hold the same value (`sameValue`), so both releases consume the
same value, end the same handles of the subtree's objects and queue the same
ends of life (`releasePaired`). Three facts give the value and keep the
storage relation:
1. The write of the whole root of an object born in the subtree lies in the
   child's trace after the launch (`ObjectBirths.written`, by a walk over
   every operation of a step). It is the comparison `written` gives at such a
   root: `ahead` leaves out the consumption, which `Machine.objectReleaseAt`
   marks. The launch has no object of the subtree
   (`ReplayEntry.startUnborn`).
2. The child's consumption of the state the statement around the site holds is
   no object release, so `ahead` applies. `Machine.objectReleaseAt` reads the
   object at the end `v` of the child's run, and it lives there:
   `SoloHeld.keptAlong` keeps every object the child's launch holds live along
   its run alone (`heldAlong`, `heldAtEnd`).
3. A release under a child's copy keeps `PlaceProjects` beside the release
   under its target. #1615's lemmas give this (`ReplayKeep.Paired.put`, by
   `ReplayRows.projectPut`), with the empty place as the value written.

**The position at the child's turn (#1166).** `memberReplayEntry` in
`ConcurrencyProof/ReplayEntry.lean` proves `MemberReplayEntry` with no
premise. `JoinChildrenFresh` could not be borrowed: its premises are a
`JoinPrefix` of the ordered replay, which `ReplayGiven` does not carry, so
the subtree's absence is proved along the paths `ReplayGiven` does carry:
the path to the actual launch and its step, the starter's birth and run
alone to `n`, the in-order launch `first`, and `JoinReplayInput.earlier`.
On each of them a step of the child's origin `z` would need `z` reserved,
and `z` is the next unstarted child of the frame's origin at the actual
launch, and still at `n` (`MemberPosition.counts`), so it is not.

* Objects: #1599's step law (`ObjectPlaces.Change.born`, `reachedRes`,
  `noneOfUnreserved`, `aloneNone`): an object is born only under the
  origin of the step that creates it.
* Walks: `FrameStep.Rel.walks` says the same of `Machine.walk?`, and the
  invariant `ReplayEntry.Entered` (`FrameStep.Inv`, empty counts at every
  unstarted origin, and a walk only under a started origin) carries it
  from the start.
* Activations: `FrameStep.Inv.acts` places each activation under a
  started child of its origin's counts; the subtree's counts are blank but
  for `(z, 0)`, so `(z, 0)` is its only activation at `q` and at the
  launch (`only_first`).
* Older roots: both stores' handles name live objects
  (`MemberFacts.soloHandles` through `ReplaySides.soloFacts`), and no
  object of the subtree exists, so no root holds a handle of one.

The child's strand, frames, redirect, holding and queue come from the
child clause of `JoinLaunch.stack`. #1166 adds four facts to that clause:
the new strand runs (`child.mode = .run`), has not completed
(`child.completed = false`), and holds the same objects and read-only
flag in its reach as the starter (`child.reach.holding`,
`child.reach.readOnly`). That it owes nothing (`child.pending = []`) is
#1168's.

**The starter's step beside the child's (#1167).** The starter is a
taken member (`JoinReady.member`, `taken`). Its run alone from its own
birth reaches every machine `w` the statement names: `MemberPosition.alone`
to the pause `n`, the in-order launch `after`, the earlier siblings to `q`
and the given path to `w`. `ObligationsSound` for the starter therefore
gives, at `w`, a step that is not stuck and `SoloRow`, with `.proved`
obtained from the starter's own launch as `pause` in `JoinLaunch.lean`
obtains it. `Env.solo` orders nothing and never terminates, so a step
that is not stuck is taken. The checks of a step that read no access of
the child, the release work of the returning activation's bindings
(`Store.held`), a share's or an atomic statement's count and a
lifecycle write's admission, then need no comparison with the child's
execution. `SoloRow` excludes every waiting control, a close and a start
included (`Control.waits`), so on that run the starter's mode stays
`.run`, and by `ReplayRunning.stack` so does the child's. What remains is
that the two rows take the same control and that the storage comparison
survives the step.

**What #1615 proves (`ConcurrencyProof/ReplayAccess.lean`).**
`memberReplayAccess` proves `MemberReplayAccess` as stated, from
`FrozenRootKept` (proof run
[51048065206](https://github.com/Ming-Research/Whitefoot/actions/runs/51048065206)).
The starter's step exists by the paragraph above, and the storage relation
goes through the step in three parts.
* The two rows (`ReplayRows.lean`, `ReplayMatch.lean`). `rowPair` runs the
  same row over the two reaches and takes from its caller that each read
  finds one value and each write keeps the relation. `rowMatched` gives both:
  a place under a copy reads as its target does, a compared place agrees by
  `ReplayStorage.ahead`, a word the child reads was born in its subtree, and
  no access of a row is an object's release, since the held object lives.
* An older object's frozen value (`olderFrozen`). `ahead` leaves it out, so
  the proof takes it back to the launch on the child's side and to `q` on
  the starter's. The read's
  handle shows the object alive at `u` and at `w`. That it had a record at
  both starts is counted by origins and not read from the handles (O5435): a
  step alone creates objects of its own origin only
  (`ObjectPlaces.bornAlong`, `ObjectPlaces.solo`), and this one's origin is
  outside the child's subtree. `FrozenRootKept` then keeps its root on both
  paths, and `JoinReplayInput.places` compares the two ends.
* The control (`ReplayKeep.lean`, `ReplayTurn.lean`). A stage records the
  events since the step began and keeps the relation of the two stores
  (`Paired`) through each write, activation, creation, share and queue. A new
  activation of the subtree is not `(z, 0)`, is not in the store at the
  launch, and no target is a binding of it (`youngAt`); a new object is none
  the statement around the site holds (`outAt`). The child's last
  return writes nothing, since its bottom frame has no destination
  (`destsAt`), and the starter's drop of `(z, 0)` there comes at the end of
  the child's run, where `ahead` has no later access to compare.

A write through a copy puts the same value at two different places, the copy
and its target, and `ReplayRows.projectPut` keeps the target holding what
the copy holds. A write at a place that stands for itself is the same write
at the same place in two stores. The lemmas for that (`deepEdit`,
`pairedEdit`, `ownedInj`, `putOther`, `putPart`, `pairedPut`, `below`,
`slotExists`, `pairedExists`, `Compared`, `Compared.put`,
`Compared.observe`) are in `ConcurrencyProof/StorePut.lean`, which the launch
proof (`JoinLaunch.lean`) also uses. The module also owns the general store
lemmas several join and replay proofs read: what a store holds below a place
(`get?_append`, `below_of`), and that agreement at a place is symmetric and
transitive (`agrees_symm`, `agrees_trans`).
`ObjectPlaces.noBirth` now follows from `noBirthValid`, which takes the object
invariant `Valid` at both machines and no path between them.

**A transfer from a child's first activation, seen from the replay
(#1167).** After a tail transfer from its first activation the child
returns from `(z, n)` with `n ≥ 1`. Before #1164's correction a return
with no caller kept its activation (`Interpreter.lean`), while the
starter, which still has the frames `rest` below, drops `(z, n)` at the
same return. `ReplayStorage.written` then compared a binding of `(z, n)`
the child wrote, present on the child's
side and gone on the starter's, so `MemberReplayAccess` failed at that step,
and `JoinReplayed.other` failed at the return for the same reason.
`ReplayStorage.untouched` leaves `(z, n)` out, as the child's footprint
begins it. This is the residue #1164 found at the join (its V1, run
50626149326), seen from the replay. A probe, `tailWrites`, which is
`tailMembers` with each inner child writing `x` in the activation it
transfers to, checked it on the machine of commit 809f20c12
(`Fixtures/MemberTail.lean` there, `proof` run
[50629846404](https://github.com/Ming-Research/Whitefoot/actions/runs/50629846404)).
With and without the transfer the decided forms `obligationsSoundB`,
`takenMembersDefined` and `premisesHold` held. With it the first child
alone returned with `([0, 0], 1)` and `x` holding 5 while the starter's
replay of it had dropped both; without it both sides dropped every child
activation. The probe was taken out again: its guards expect the machine
before #1164's correction, which ends a replacement activation at its
strand's last return and adds the same check on `tailMembers`. On the
corrected machine the child's return drops `(z, n)` as the starter's does.
The loss of the copies that the drop of `(z, 0)` owed by such a transfer
causes is a pending step, outside this statement (O5352); #1613 excludes the
transfer from the members the statements speak of (below).

PAR-1 bars a member one of whose rows leaves it other than by its normal
continuation, and a self-tail transfer is a return statement [FN-10]. The
model records that bar as `Member.leaves` in `Permission.lean`, and
`MemberSite.unbarred` gives `leaves = false` for each taken entry. Unlike
`mayWait`, which `SitesFaithfulIn` ties to a waiting control and `SoloRow`
excludes on a run alone, `leaves` is tied to no step of the machine. A
premise stating on the machine that a taken member's first activation makes
no tail transfer would hold of a source program only if the construct
table never makes a member's first frame a function body; #1613 took it
(below).

**A member's first frame makes no tail transfer (#1613).** The machine ends
the activation a self-tail transfer leaves in the step that follows the
transfer (`Pending.drop`), and a member's first activation `(z, 0)` holds the
member's copies of the cells it accumulates, which the join reads. A transfer
from the member's first frame therefore loses the copies. `tailMark`
(`Fixtures/MemberSteps.lean`) is the witness: its first member writes the mark
`M[0]` and transfers, and the entry exits with 1 run in order and with 0 where
the site is taken, the join having found no mark (its guards held on the
machine of commit 316143a16, `proof` run 50627439207). A
member that only transfers, touching no cell (`tailNoTouch`, O5360), loses its
copy of an operation cell as well, and the taken site's join is stuck. So
`MemberSite.Contributions` is false at such a site, whatever the member does
with the cell.

Three ways were open. Keep each child's first activation until the join (the
rejected line of the decision `nested-joins-require-the-returned-copies`)
changes the transfer's cleanup and the replay's queue clauses. Hang the copies
on the member's strand instead of a binding of its first activation adds
machine behaviour for a state the source cannot reach. The third adds a
premise: `StepsFaithful.firstFrame` (`FirstFrameTailsIn`, `Concurrency.lean`)
says that a transfer from a member's first frame, the frame of `(y, 0)` for a
member `y` of the machine, taken or in order, happens only where the member's
view has `leaves = true`, that is, a row that leaves it [PAR-1]. A
self-tail transfer is the sole expression of a `return` statement [FN-10],
whose control only reaches the function's return sink [GRAM-13], so a
member whose view says it leaves has no permission (`Member.barred`) and
`MemberSite.unbarred` gives `leaves = false` for each taken one. The
premise is decided by `firstFrameChecks`, a conjunct of `premisesAt`, and
follows from a walk like the other forms (`PremisesWalked.stepsFaithful`). It
is used: `Turn.firstFrameKept` (`ConcurrencyProof/MemberLineage/Rows.lean`)
shows that a taken member's transfer is never from its first frame, so the
drop it queues is never of `(y, 0)`, by the same reading of the launch's view
that excludes a waiting step from a member.

The source-derived code has no member whose first frame is a function body: a
member's entry is its call statement's row (`memberCallRow`, which gives a
call), so a callee's transfer is from the callee's frame, ending that frame's
activation and not the member's. The source rows give that transfer for
`return musttail f(..)` (`tailRow`, `Rows.lean`). The hand-written
`tailMarkNested` is the positive control: the member calls a
function that transfers, the premise holds, and the two choices end alike.
`tailMark`, `tailNoTouch` and `tailMembers` fail it (`firstFramesHold`) while
every other premise holds (`proof` run
[50797057241](https://github.com/Ming-Research/Whitefoot/actions/runs/50797057241)
on commit ebe63eab1). With the check made vacuous in the fixtures, which is
the premises before the change, the eight guards that say it fails went red
(run
[50797059581](https://github.com/Ming-Research/Whitefoot/actions/runs/50797059581)
on commit eee1de69a). A context's first activation is not a member's:
a started context has no copies, and its first activation ends at its own
last return or transfer, before the join of EXEC-2 (O5353, `tailStarted`,
`SpawnResultRelease.lean`). Nothing reads it between the two points, since no
frame or reference reaches it, so the execution differs from the sentence
in nothing observable; the machine is left as it is.

**The child's run from varied copies (#1167, #1614).** The child's facts
`ObligationsSound` and `MemberFacts.soloHandles` give hold on its run alone
from the actual launch `b.start`, not on the run from `varied`. For each
machine `u` of the varied run, `MemberSite.Contributions` with `s :=
varied` and `t := b.start.store` gives a machine `u₀` of the actual run
with the same child record, trace, origins, objects and activations and
the same store outside the bindings of the child's subtree. The child
record counts the child's steps, so `u₀` is the machine of that
deterministic run after as many steps as `u`, and the successor of `u`
pairs with the successor of `u₀`. The row facts at `u₀` speak of `u₀`'s row,
whose events are those `u`'s row adds to the common trace. Two consequences
for #1167 follow (by reading). A word the child reads or claims is private
to it at `u₀` (`SoloRow`), and `Machine.privateWord` requires, through
`handlesConfined`, the child's origin to be a prefix of the word's
(`Concurrency.lean`), so the word was born in the child's subtree and
`ReplayCompared` compares it with no condition on its life. A frozen value
older than the replay that the child reads is live at `u₀` by
`HandleSources`, so `FrozenRootKept` from `b.start` keeps its root at `u₀`,
which is `u`'s; on the starter's side the root at `q` is the varied one by
`JoinReplayInput.places`, and `FrozenRootKept` keeps it from `q` to `w`,
the object being live at `w` by the starter's own `HandleSources`. To use
`places` at an older frozen read the access proof passes the hypothesis
`LivesInReplay c env b z q o` that `places` now takes (#1600): the starter's
run alone from `q` to `w`, every step of it under the child's origin, which
is the path `FrozenRootKept` already needs, and the liveness of `o` at `w`
that the starter's own `HandleSources` gives at the step that reads it.

**What a row step keeps (#1167).** `SoloRow` at the starter leaves the
controls goto, call, return, tail transfer, an overlap site in order,
creation, share, scope exit, a host call that does not wait and input. In
none of them, nor in a row, does an object's life or a handle end, so the
condition on life in `ReplayCompared` changes only by a creation. A write of
a row or of a lifecycle step reaches an older object's root only at the
state the statement around the site holds: a frozen root admits reads, a
word only claims, and every word the child claims was born in its subtree.
The new objects get the record and walk of the one control both sides
take. So the two facts #1169 adds to `ReplayStorage`, the walks in `fresh`
and older roots apart from the child's objects, survive each such step on
both sides.

**The lemmas both replay proofs share (#1167, part 1).** The proof of
`MemberReplayAccess` is split: the lemmas below come first, in
`proof/Whitefoot/ConcurrencyProof/ReplaySides.lean` (namespace
`Kernel.ReplaySides`), and the statement's proof follows once #1164 has
merged (#1169's position is on main), so that it and the cleanup proof
(#1614) use one copy. None of them reads `ReplayAt` or `ReplayStorage`,
and they do not compare rows, so neither the copy-to-target map of #1168
(`MemberSite.onStack`) nor a form of `rowControl` is among them; the access
proof compares two reaches through that map and will state the form it
needs. Lean checks them with Lean's three standard axioms only (`proof`
run [50640586804](https://github.com/Ming-Research/Whitefoot/actions/runs/50640586804)
on commit 985cb15c0). What they prove:

- *A member's run alone.* `Launch.fromBirth` (`JoinLaunch.lean`) derives
  `.proved` from a `MemberStart`, through the step's `StepFacts.birth` and
  `MemberSite.unbarred`, with `Valid` and an unended execution along the
  run; `pause` now reads it. `soloFacts` adds, at every machine of a solo
  path from a `MemberStart`, what `ObligationsSound` and
  `MemberFacts.soloHandles` give there and the invariants `OtherStep.Inv`
  and `FrameStep.Inv` (the record `SoloFacts`). It serves the starter at
  `w` and the child at the actual-copy machine alike. `starterPath` joins
  the starter's `paused.alone`, `first`, `input.earlier` and the given
  path, whose filters weaken to `True` (`loosen`); its `MemberStart` at
  `b.before` holds at `m` because `b.Occurs` reaches `m` from `b.start`,
  and `memberLineage` supplies its launch (`MemberHistory.launch`).
  `starterStep` then gives the starter's next row step, defined, through
  `Launch.soloStep`, with mode `.run` from `PlaceSource.soloRunning`, the
  public form of `soloReady` in `MemberPlaceSources.lean`. `childBirth`
  gives the child's `MemberStart` at `b.start` from
  `MemberWaiting.children` with `b.Occurs` (`startOf`), and
  `JoinProtection.startsAt` (`JoinAvailable.lean`) its `b.Starts`.
- *The events of the actual-copy run.* `stepKinds` shows that a step of a
  strand that runs rows, at a machine where its rows have `SoloRow`,
  appends a row's accesses and quiet events only (`quiet`: no close, no
  read, no claim): `controlEvents` lists what each control that does not
  wait and ends no atomic statement appends (`ControlKind`), its return in
  `returnEvents`, and `controlAdds` reads from it that those events are
  quiet; `pendingAdds` takes the steps a strand owes. `controlFine` and
  `controlSourced` read the same split. For the steps a control queues,
  `controlQueue` and `controlSourced` read `controlOwes`
  (`ChildQueue.lean`), so a new control is treated once in each. The only `.close` event comes from `close`
  (`Objects.lean` line 301), a waiting control, and a shared access is a
  read or claim of a word (`Access.shared`, `Store.lean` line 141), so a
  shared access is always one of a row's. `actualEvents` proves by
  induction over the run that no event after `b.start.trace.size` is a
  `.close`, that each shared access among them names a word born in the
  child's subtree (`ChildEvent`, through `privateWord`), and that a frozen
  value a row reads lives at the machine whose step reads it (`ReadLive`,
  through `HandleSources`).
- *What passes to the varied run.* `paired` states the pairing
  `Contributions` gives: for each varied machine, an actual-copy machine
  with the same child record, trace, origins, objects and activations.
  `variedEvents` carries `ChildEvent` to the events of the varied run, with
  no pairing of one step with one step. `variedReadLive` shows that a
  frozen object a varied step reads lives at the varied machine before the
  step: the actual step that made the read comes at or after that
  machine's pair (`soloComparable`, and the trace only grows, `grows`), and
  an object never comes back to life (`aliveBack`, from `Progress` in
  `MemberOtherSteps.lean`). The varied row's control need not be compared
  here: the access proof shows that the starter's row reaches it, and the
  starter's own `SoloRow` then makes it one that does not wait.
- *Objects another strand holds.* `heldLive` shows that an object a strand
  other than the child holds at the launch, live there, stays live along
  the actual-copy run: the child's steps keep that strand's record
  (`FrameStep.Rel.strands`), so `handlesHeld` counts it (`heldCounted`),
  `HandlesCountedIn` gives the live object a handle at each machine, and
  `Progress` lets only an object with no handle end its life.
  `variedHeldLive` carries it to the varied run.

The definitions they read, `Launch.Valid`, `Launch.Running`,
`Launch.soloStep` and the `OtherStep` relation and invariant among them,
are public now; making them public changed no statement.

**The replay's control (#1168).** `memberReplayControl`
(`ConcurrencyProof/ReplayAdvance.lean`, with `ReplayControl.lean`,
`ReplaySteps.lean`, `ReplayEffects.lean` and `ReplayPlaces.lean`) proves
`MemberReplayControl`; Lean checks it with the three standard axioms. What
the proof needed besides the statements of #1130:

- *The queues compared through the copy's target.* `ReplayRunning.stack`
  required the two filtered queues to be equal. A member that releases its
  accumulated cell through the reference it was passed and writes the
  value back is admitted by the premises, and then the child queues the
  release of its copy where the starter queues the release of the cell, so
  no starter position matches. `Fixtures/ReplayQueues.lean` builds that
  member at a nested site and shows on the machine that the views are
  permitted, that `obligationsSoundB`, `takenMembersDefined` and the
  premise checks hold, and that the two queues differ. The clause now maps
  each of the child's release places through `MemberSite.onStack`, copy to
  the target it stands for with the suffix kept (`Pending.onStack`), and
  `MemberReplayCleanup` pairs the heads of the queues through the same
  map. No other clause changed.
- *No waiting control in the replay.* Every starter machine lies on the
  starter's run alone from its own launch, where `ObligationsSound` makes
  every row's control one that does not wait and is no end of an atomic
  statement, and #1167's step gives the child the starter's control. So
  the child neither launches nor joins, begins no atomic statement and
  makes no waiting host call; the third case of `ReplayRunning.frames`,
  for a context a member launched, is never reached (O5354).
- *Objects the statement around the site holds.* A child's tail transfer
  or scope exit may release the whole state of an object the starter's
  atomic statement holds, and the two filtered queues keep that release
  only where the object is live on both sides. No premise relates an
  older object's life across the two executions. The proof takes the
  statement `SoloHeldObjectsLive` (a member run alone from its actual
  launch keeps live each object its statement holds), used for the
  starter directly and for the child through the actual-copy run that
  `Contributions` pairs with the varied one. #1168 left it open; #1629
  proves it without premises in `ConcurrencyProof/SoloHeld.lean`, from
  the ordinary run's invariant at the member's launch and the member's
  own steps. The liveness of held objects across a step is one fact there
  and in `HeldObjectsLive` (`ConcurrencyProof/HeldLive.lean`, #827).
- *The child's launch.* The child's clause of `JoinLaunch.stack` now also
  says that the child owes nothing at its launch, which the child's record
  along its run starts from; it only strengthens a conclusion.
- *Storage passes through.* Every `ReplayStorage` of the conclusion is
  taken whole from #1167's step or from the cleanup statement, so #1169's
  walks and older roots, and #1164's observed places, pass on unread.
- *The last return.* The child's last return ends a replacement
  activation (`Machine.lastReturn`), and the child's frames and queued
  drops name only its subtree's activations, so at the completed position
  the subtree keeps only its first activation, the clause #1164 added.

**A launch selected by a read (#1127).** The question is whether the
two invocations of `execRow` reach the same `overlap`.
`MemberSite.Occurs` gives only the actual invocation. In
`proof/Whitefoot/Step.lean`, a read, consumption or claim chooses the
rest of the row from the value it sees. Equal frames alone leave that
choice open.

Consider this attempted counterexample on the machine of
`proof/Whitefoot/Interpreter.lean`. Use empty orders, no exhaustion,
no objects, no accumulated cells and only ordinary names. Take the
outer two-statement run and the inner loop. All returns give no result.

1. The root writes zero to its scalar binding `p` and launches `[0]`
   and `[1]`, passing each a reference to `p`. Call this machine `start`.
2. Strand `[1]` writes one to `p` and returns. This gives `b.before`.
3. Strand `[0]` reads `p` and launches one iteration with that value
   bound to `a`. Stop at `m = b.start`, with the child still running.
   The iteration and the continuation just return.

Use `n = start` for the pause of `[0]`. In `ConcurrencyLemmas.lean`,
`MemberPosition.birth` uses step 1 and the suffix to `b.before`,
and `alone` is reflexive. Step 2 leaves the lookup, id, frames, reach,
pending work, completion, result destination and counts under `[0]`
unchanged. The only changed store lookup is at `p`, where step 2 itself
refutes `OutsidePreserves`. Thus the conditional storage comparison
admits this pause. Step 3 supplies the launch and the same waiting
record at both lookups of `MemberWaiting`. Its one new child owes no
completed position. In isolation the row would bind zero instead of
one, violating the argument clause of `JoinLaunch.stack`.

The obstruction is in `MemberFacts` in `Concurrency.lean`. The references
make the accesses local. Only a `start` control invokes the restriction
in `StartArgsAreValues`. The names pass `CopyNamesApart`. Handle counts,
object lifetimes, cell laws and target rights are vacuous here.
With no cells the two copy starts in `MemberSite.Contributions` coincide.
The isolated rows can run to return with the same access views, and a
loop view fits one iteration. But `StepsFaithful.covered` requires the outer
views to cover the write and read. The root binding belongs to neither
member, and neither event is object cleanup. A covering place for this
whole binding can only be the binding itself. In `Permission.lean`,
`pairOk` cannot use two reads, and `SitesFaithfulIn` rules out an
accumulation with an empty cell list. Unresolved places cannot pass
this pair. Proving separation of the two resolved places would violate
`SeparationSound`, so `PermittedChoice` and the remaining premises
cannot all hold. This trace gives no counterexample to the statement.

**Conditional launch correspondence.** `JoinLaunch.lean` takes two
statements from `ConcurrencyLemmas.lean` as explicit arguments.

```lean
theorem memberJoinLaunch_of (restrict : MemberFactsRestrict)
    (places : MemberPlacesStable) : MemberJoinLaunch
```

Restriction (#1133) is proved by `memberFactsRestrict`. Protection
is proved by `memberPlacesStable` (#1525), which applies `memberPlacesStable_of`
to its five proved parts. Both proofs are independent of join transfer.
`proof/Fixtures/MemberSteps.lean` passes the implication's result to
`memberJoinTransfers_of`. `MemberJoinLaunch` itself is proved without
premises by `memberJoinLaunch` in `JoinStart.lean`, which applies the
implication to the two proved inputs, and its row is proved. Proving these
inputs again inside the launch proof would repeat the treatment of object
cleanup in earlier prefixes and of outside writes through references and
handles.
The waiting-target conclusion of protection only concerns reductions.
The proof uses the running conclusion at `b.before`.

1. `launch` concatenates the actual launch and its suffix to witness
   `PassesThrough` and restrict the endpoint facts. The committed
   launch gives an unended machine and an incomplete starter there.
   Keep the supplied `start`. Invert its birth step on the newly added
   taken pair. Only `startMembers` adds such a pair. Locate it in the
   appended suffix described in point 5. Recover its outer site, index
   bound and nonempty id, keep membership through later steps, and apply
   `MemberSite.unbarred` at that outer site to obtain the proved obligations.
2. `alone` applies `ObligationsSound` along the supplied solo path. Its successful
   rows cannot end execution by `Control.waits`, and the last return
   of a non-root strand cannot end execution. At the pause the equal
   filtered queues and the solo head condition force an empty queue.
   The frames agree and the strand runs. The non-stuck guarantee,
   absence of exhaustion, open orders and the absent termination give
   `soloStep` a committed step before comparing controls, whatever that
   control is. Row events are emitted before the
   control and retained in `stepEvents` with recording on.
3. Each solo row access is a `MemberNeeds` place. Use admission for
   held state, `SoloRow` and `HandleSources` for frozen selections and
   live private words, and the ordinary storage clause for bindings
   and constants. `common` applies protection at the pause. `rowControl`
   compares successful rows by induction, keeping equal lookups for the remaining
   solo operands. For a paired update, a write at or above the operand
   supplies the new subtree, a descendant write edits equal subtrees
   identically, and a disjoint write preserves the lookup. The first different
   operand is thus impossible even after earlier writes in this row.
   The common control fixes the entries, arguments, cells and continuation.
4. Both paths preserve `Valid`, a machine invariant independent of the choice
   of overlap. Each strand id, frame origin and live activation origin
   is empty or has the form `o ++ [i]` with `i < (counts o).started`.
   Each frame origin extends its strand id and each populated binding
   has a live activation. Calls keep the origin. Starts and both forms
   of overlap allocate consecutive indices and advance the bound.
   Check this on the actual prefix and then from the actual birth along
   the solo path. The activation-number bound in `ReachableWellFormed`
   alone permits activation zero even at an unused origin, since
   `Counts.acts` defaults to one in `Strand.lean`.
5. `started` and `ordered` describe each launch function by induction on
   its entries, independently of the machine invariant. For an origin
   `o` with initial started count `d` and first member index `k`, entry
   `j` adds id `o ++ [d + j]` with key index `k + j`. Describe the entire
   suffix added to `members`, including its length and taken bits, so
   every new pair can also be traced back to an entry. Both descriptions
   give the activation additions and count change used in point 4.
   `startMembers` appends child strands with their redirects and returns
   the ids. `inOrderMembers` returns frames in entry order. For ordinary
   names compare `bindArgs` by its fold from the previous binding, since
   an argument name can repeat. Only reserved names receive extra copies.
   At the paused launch use point 4 for freshness, `MemberPosition.counts`
   at the frame origin for equal starting counts and the waiting lookup
   for the actual ids. Match the two descriptions at each index to obtain
   `JoinLaunch`. With no entries the site count still advances and the
   continuation is already on top.

**The termination in the isolated run.** Point 2 needs the solo step
before the two controls are known to agree, so the step's turn must not
depend on its control. On main's machine the solo execution kept the
inputs' termination. A member's host call that does not wait is defined
in a member, and once the termination's count is reached it takes no
turn in the solo execution either. That count includes host effects of
strands outside the solo execution. Such a step has no `MemberNeeds`
place, so protection names none of the places its row read. The premises
then no longer fix the values that choose the control. This gap in the
premises is not a counterexample to `MemberJoinLaunch`.
`terminatedOrder` in `proof/Fixtures/MemberSteps.lean` is the witness.
The host terminates once no host effect has taken effect. The actual
step of member `[0]` is not in turn, and the solo step is taken. Its
guard fails with main's definition and holds with the correction. The
correction leaves `termination` out of `Env.solo`. `PremiseWalk.solo`
reads the solo step as a step of that environment with open orders.
Every other merged proof passes unchanged. The open statements over solo paths
now also cover a member's host calls after the termination's count.
Weakening `MemberNeeds` to a defined but untaken step is the alternative.
It would change the proved `MemberPlaceSources` and `MemberObjectPlaces`.

**How the frame lemmas divide.** A strand's step is not only a row's
control: `stepStrand` also steps by an owed release or end of life and by
the modes of a strand that is joining, at a host call or in a begun atomic
statement. Block A defines one total classification of a strand's step into
the three classes above (`stepClass`, into `StepClass`), a Lean `match` with
no catch-all arm over the pending entry, the mode and the row's control
(`Control.stepClass`, `Pending.stepClass`), so that a constructor part L6's
model adds does not compile until it has a class. The frame statement of
reads is written at a class (`FrameRepeatsFor`), and F1, F2 and F3 each prove
its conclusion at one class (`FrameRows.repeats`, `FrameObjects.repeats`,
`FrameSites.repeats`). They ask of the two machines only
`FrameSample.Framed`. `FrameRepeated.repeats` joins them, which splits the
class and not the step function. The frame statements of writes and records were written the
same way until item #1197 proved them whole, by one walk over every kind of
step (`StepWalk`), whose case analysis of the step function is the one
`MemberRestrict.lean` uses too; a constructor part L6's model adds is then
one more case of that walk. The blocks that take a frame lemma as a premise
take the whole statement: `FrameWrites`, `FrameRecords` or `FrameRepeats`.

**What F1 to F3 share (#825).** The row executed from two stores
(`rowAlike`), one write of a lifecycle step or several (`writeAlike`,
`writesAlike`), and the end of an activation (`activationEnd_alike`,
`Agree.drops`) are proved in `ConcurrencyProof/FrameReads.lean`. `Agree` holds
what two machines keep in agreement while a step builds them, and each
operation the step function composes keeps it. `stepEvents_alike` gives alike
events. F1 to F3 split the step function for their own class and compose
these. `FrameFromEvents` is proved there whole by the walk of `StepWalk.lean`,
which now says which activation a step drops (`Drops`) and that the events it
appends on their own change no object (`EvKind.touchesObject`).

F1's proof (#824): `FrameRows.lean` builds a step at both machines side by
side (`FrameSample.Pair`). `controlAlike` has one case for each control of the
class after the row, `resumeRepeats`, `produceRepeats` and `terminateRepeats`
the steps that execute no row. Each writes only places the step's events name,
so the agreement at those places carries the writes over. A return reads which
values its activation holds, which `heldAlike` compares. The turn of a step
at the second machine reads only the host's termination, at as many places as
the step has host events (`StepCounts.strandTally`).

F2's route (#1859): the seven controls of the class after `rowAlike`, namely
create, share, close, scope exit, and the beginning and end of an atomic
statement with the reads of its row; the three steps a strand owes, a
release, an end of life and a drop; and a begun statement's word read, effect
and reread. `StepCongr.lean` splits the step function in the same cases for
two machines.

F3's route (#826): `FrameSites.repeats`. The start is `repeats_start` of `FrameSample.lean`. A
site in either order and the two joins are `repeats_control` after `rowAlike`.
The step of a joining strand adds up the copies of the cells and moves the
results, each operation taken alike by both machines (`Quiet`), and then ends
the first activations of the strands it joins. The members of a site take
their identities from the counts of the site's origin, on which the machines
agree, so neither machine has them before the step (`Fresh`). Under the first
form of `ReadsAgree` the statement was false at the last of these: a join
records the end of the scopes that have not ended in the first activation of
each strand it joins, and the first form did not compare those activations.
`endedApart` and `tailApart` (section 2) are the two instances.

Item 835 is the delivery of F1 to F3 and proves nothing of its own. A
starts now, and S has merged (PR708); Z starts when the other blocks have
merged and item 777 has proved `ReachableWellFormed`. A block whose proof splits the step function
by cases starts after A and part L6's model have merged: F1, F2, F3, I, G1,
G2 and M1, by the routes of section 5. The column "Splits the step function"
says which. With the shared statements written, X, R2, M2b and M2c take as
premises only statements, each of which the table above names, and none of
them a step of `stepStrand`: they prove by those statements (inferred: no
proof of them is written), so they need only A, and part L6's two host steps
then come to them as added cases of an induction over `Reaches`. The three
parts of R2 follow the events of a step, so they walk over its kinds
(inferred). The names in
the table are those of `ConcurrencyLemmas.lean` and `Concurrency.lean`, and
`theorems.txt` groups part L12's rows under one comment line for each block,
naming its item and file.

**Part L6's model.** Item 494 (part L6, calls and effects) has not merged on
2026-12-07: `theorems.txt` on main has no row of part L6. Its branch was read
at c27cba897, and it changes the step relation, so a proof that splits the
step function by cases would be redone by it, which is why the blocks that
do so wait for it, as items 777 to 779 of part L1 do:

- `Reaches` takes steps of a source, which is a strand or one of two steps of
  the host (`stepAt`): the host produces the outcome of an outstanding host
  call and writes through the call's arguments (`produceStep`), or terminates
  the execution (`terminateStep`).
- `Control.call` writes a list of results and `Control.ret` returns one;
  `Control.tail` replaces an activation; one `Control.host` carries the host
  function, its arguments, whether it waits and the places the host writes;
  `Control.endExecution` is a host call; a strand owes the drop of a replaced
  activation (`Pending.drop`).
- It edits `Concurrency.lean` where the statements name these (`Control.waits`,
  `EvKind.observed`, `MemberReordering`, which also keeps the host's writes
  and the termination).

Item 494 merged second, and its merge brought block A's statements to the
step of a source: the frame lemmas, the exchange lemma, the step labels
(`StepLabel.source`) and the serial and late executions are over `stepAt`
and a `StepSource`. The host's two steps are of the class of rows
(`sourceClass`) and concern the strand whose call the production is for, or
the root context for the termination (`StepSource.concerns`); two steps are
independent only when they concern different strands and neither ends the
execution (`Event.ending`). A host effect reads whether the host's
termination has come at its place in the order of host effects
(`terminatesBy`), so `ReadsAgree` also compares that at each place the
step's host effects take. Block F1 proves the host's two steps with the host
call. The status of an execution the host terminated is the host's input
and holds no handle of the program, so neither the count of an object's
handles (`handlesHeld`) nor the check that a word's handles stay within a
member (`Machine.handlesConfined`) reads it as a holder.

**So that the change leaves A's statements standing**, A states a frame
lemma over a step's footprint and not per control: what a step changes of
the store lies under the places its writes and consumptions name or is a
binding of an activation it begins or ends (`FrameWrites`, `InFootprint`);
it changes no other strand's record but those it starts, no object's record
but those its events name, and no origin's counts but its own
(`FrameRecords`); and a step is taken, with alike events, at every machine
that agrees with this one on what it reads (`FrameRepeats`, `ReadsAgree`).
The decidable forms hold at every machine the scripts' executions pass
through, the creations and ends of life of `consumer`, `closeInStatement`
and `lateRelease` among them. Item #1197 proved `FrameWrites` and
`FrameRecords` by the walk over every kind of step, and #825
`FrameFromEvents`; F1 to F3 prove `FrameRepeats` by cases over the controls
(`frameRepeats`).

**Shared with part L1.** Item 778's lemmas are proved by the one comparison of
a step from two machines in `StepCongr.lean`, which `StepsIgnoreTraceAndCounts`
shares; they take no frame lemma. The frame lemmas are the ones `StepsCommute`
(item 779) needs; what it needs beyond block X's exchange lemma is in section 6
("The exchange") and in `LEAN-L12/779.md`.

**What the source rows give.** The construct table's rows include starts
and atomic statements (`proof/Whitefoot/Rows.lean`, `sourceRowWith`).
A start moves or copies each argument into the call [WAIT-3]. If an argument
evaluates to a reference, the row has no step. Proving that a well-typed
call always passes this check still needs the argument types. Ordinary
calls and the members of a site can take references.

For every `SiteCode`, [SourceRowsProof.lean](../../../proof/Whitefoot/SourceRowsProof.lean)
proves `StartArgsAreValues` on the rows for every point and store. Only
[`siteRow`](../../../proof/Whitefoot/SourceSites.lean) produces an overlap
control. `siteRow_finishes` proves that its cell list is empty, which gives
`CellsAccumulate` and `CellsLawfulIn` for these codes.
It leaves `SitesFaithfulIn` to the correspondence between sites and views.
The scripts in `proof/Fixtures/Concurrency.lean` also exercise sites with
listed cells.

### Can the induction recover a child's launch? (#1035)

`MemberWaiting.children` needs a return from the starter's particular
`b.start`. Both original transfer conclusions quantified the subsequent
position's start again. Does the machine identify it, or can a comparison be moved
to a different start? Check this in `proof/Fixtures/MemberSteps.lean` on
two paths with the **same machine**, including the trace and strand step
counts. Move an event-free step of another strand across the launch.
Different launch machines would rule out uniqueness alone.

Compare the isolated returns themselves, including a child executing an
inner site in order. Move a call that binds a parameter across the launch
and let it return before the common endpoint. Test a child independent
of the parameter and one that reads it. A missing isolated return at one
start would rule out extracting the required position from just a return
at the other start and reachability. Check locality and the isolated
obligations separately. An example that fails either does not refute an
implication that assumes `MemberFacts`.

**Result on the machine.** In the [first completed probe](https://github.com/Ming-Research/Whitefoot/actions/runs/48995999427/job/150701223751)
both deliberately contrary assertions failed. The launches separated
by a `goto` differed, and the child that read the parameter did not
return in isolation from before the call. In the [check with those
outcomes asserted](https://github.com/Ming-Research/Whitefoot/actions/runs/48996719629/job/150703579367)
the only reported error was the missing `memberPrefixesMatch_of` at the
composition example. These are executable checks and an argument about
the witnesses below. They do not prove a negation of a transfer in Lean.

In `launchOrder`, the root starts [0] and [1]. Strand [0] takes a
`goto`, calls a function with parameter x and returns from the call.
Strand [1] starts [1,0] and [1,1]. Child [1,0] starts and joins two
children itself, then returns. In isolation it executes those two as
frames in order. At the common endpoint both children of [1] have
returned and [1] can join. The step of [0] after its call visits an
empty site. This puts its counts at the head of the list in both runs.
`sameEndpoint` compares all the machine fields in order and checks that
the endpoints contain no function-valued operations to compare.

| Position of [0] when [1] launches | Steps of [0] at isolated return | Child independent of x | Child reading x |
| --- | --- | --- | --- |
| Before the call, after the goto | 1 | Returns | Stuck on the read |
| Inside the call | 2 | Returns | Returns, fails locality |

Moving only the `goto` also gives a common machine. The isolated
returns of the independent child keep step counts 0 and 1 respectively
for [0]. So even when both executions succeed, the **same** solo machine
cannot serve at both starts. Only [1,0] steps in `StepsAlone`, its
in-order site starts no strand and the completed child can step no
further (`stepBy_completed`). The independent child does have another
witness. The changed step count alone says nothing against that.

Nor is `OutsidePreserves` independent of its left endpoint. Move the
return of [0] with **no arguments** across the launch. The two machines
coincide just after both steps. From the earlier launch this return
itself refutes protection for the binding x of activation ([0],1).
Its value is absent on both sides, but its existence changes. From the
later launch the activation is gone and cannot be recreated in this
script. The test checks the return, the common machine and the two
existence bits. Extending a path on the right is different. Protection
on the longer interval implies protection on the shorter one by
extending each suffix in the definition.

**What fails if only the comparison is used.** Take the child reading x
and the two starts in the table. Each is a birth of the same member
on a path to the common endpoint. From the second it has a completed
position there. Its frames and pending work are empty, its reach is
unchanged and its inner site advances the same origin counts under
either choice. The isolated store retains [0]'s call. Every whole
binding of that activation fails protection by [0]'s return. Strict
subpaths are absent in both stores since x is scalar. The other
activations and values agree, with the inner activations gone in both
executions. From the first start no isolated machine can supply the
completed position. The only solo path executes the site and the two
returns, then has no step at the read. Thus a `MemberPosition` from
some start and a `MemberStart` at the retained launch do not by
themselves give a position from the latter, even with a fresh choice of
solo endpoint. The missing read violates `ObligationsSound`. The
successful read of [0]'s parameter violates `RowSources` since there
is no reference to it. This example cannot refute the statements with
their full premises or show a stuck accepted program.

**Selected composition.** Keep the birth supplied to the ordinary
transfer in its running or completed result. On suspension keep the
input position at the row and identify the launch's before and after
machines with this step's two machines. For the join, let a witness of
`MemberWaiting.paused` select the birth in the successor position.
The in-order suffix already relates the two solo endpoints. These are
stronger preservation conclusions only. Forgetting the extra information
must recover the old conclusions, including definedness before the turn
test. No new condition on programs, schedule record or equality of
arbitrary starts is needed.

Keeping the existential results would require a separate replay argument
using the semantic premises, including locality, across the whole
isolated prefix. Allowing each child its own start at the join would put
that argument into the use of `MemberSite.Contributions` and
`MemberSite.CopyStarts`, both about the particular launch. Retaining
the birth where the step is proved instead lets the induction use
the same transfer for a child at any depth.

### Five parts of the prefix proof

The contracts are in `ConcurrencyLemmas.lean`. The projections and
conditional composition are in `ConcurrencyProof/MemberPrefixes.lean`.
The three machine facts below are independent proof obligations.
None assumes the conclusion of the induction.

1. **Interfaces and examples (#1035).** In `MemberStepTransfers`,
   `MemberAdvance` keeps the input launch. Given the position from
   `start` to `n`, the running or completed successor has a position
   from `start`. A suspension returns a `MemberWaiting` with the same
   `n`, an incomplete
   starter and a site whose `before`, `starter` and `start` are the
   input machine, input strand and committed successor. In
   `MemberJoinTransfers`, `MemberResume` returns the resumed position
   from each witness of the paused position at `n` along with the existing
   in-order continuation facts. `MemberStepResult.comparison` forgets
   the ordinary start and `MemberStepResult.resumed` chooses the witness
   from `MemberWaiting.paused`. Both retain the raw step and effects.
2. **Restriction (#1133, `MemberFactsRestrict`).** Given `MemberFacts`
   at the endpoint and `PassesThrough` for an earlier machine, give
   `MemberFacts` at that machine with all the same parameters.
   This includes `CoveredIn`,
   whose test for object cleanup reads the object record as well as
   the trace. Extending a suffix suffices for the premises already
   quantified over paths through the endpoint.
3. **Birth (#1134, `MemberBirths`, proved).** Each `stepAt` on the path retains
   every old member pair. A host production adds none.
   Each new taken pair has a fresh strand identity,
   an incomplete running strand and a `MemberPosition` with both
   machines of its isolated path equal to the committed successor.
   At a taken launch every new pair is taken. In particular this
   supplies the key's taken bit for each child of the new waiting
   starter. Entries added in order have no such strand obligation.
4. **Other steps (#1135, `MemberOtherSteps`, proved).** In an unended prefix,
   every step except the taken member's own must retain its lookup and
   carry each of its `MemberPosition` witnesses to the successor
   with the same birth and solo endpoint, including completed
   positions. This includes host production. A taken member cannot
   submit a waiting call, and `OutsidePreserves` accounts for writes
   through another context's arguments at production [HOST-2, HOST-3].
   Use the source facts at both ends of the step. A waiting
   starter needs the unchanged lookup and an extension of its launch
   path. Its children can change, so part 5 rebuilds the child clause.
5. **Induction (#1132, `MemberPrefixInduction`, proved).** From parts 2–4 and
   `MemberPlacesStable`, `MemberStepTransfers` and `MemberJoinTransfers`,
   derive the family of positions below at each unended endpoint. Part 1 proves that
   the family gives `MemberPrefixesMatch`. The same projection
   supplies the waiting comparison at an intermediate join.

**The family at one machine.** `MemberPrefixFamily` uses one function
from member pairs to launch machines for the whole prefix. Only entries
for taken pairs in the current machine matter. At a launch keep the previous entries
and assign the committed successor to each new taken pair. The function
is a proof witness. The machine records no new data.

For each taken pair `(y, k)` give its current strand lookup and one of
the following.

* An ordinary or completed `MemberPosition` from the assigned launch.
* A `MemberSuspension` with an incomplete starter, the `MemberWaiting`
  **at the nested launch** `b.start` with this same strand record, and
  a path from `b.start` to the current machine. Give the paused position at `b.before` from
  the launch assigned to `(y, k)`, with the same solo endpoint as in
  the saved waiting record. Each pair added by the nested launch
  remains present, is taken and has `b.start` as its assigned launch.

**Extracting the current comparison (#1035).** A completed strand
cannot be in the second case. Its first case supplies a solo return
from its assigned launch. For a waiting starter, extend the occurrence
of the saved launch along the path and use the current lookup. For
each id the saved child clause supplies a key newly added at that
launch. Look up that pair in the family to obtain its current strand.
If complete, apply the completed-strand result and substitute the
assigned launch equality. This proves `MemberWaiting.children` at
the current machine, including for a child that itself joined. It
requires neither a return from a running child nor a recursive
construction of its waiting comparison. Quantifying the family once
outside the member lookup keeps these choices common to a parent and
its children.

The three machine facts concern the execution under consideration.
Both step statements require unended endpoints, since an ended
machine takes no further step and the prefix conclusion requires an
unended endpoint. Section 8 applies throughout.

**Induction proof (#1132).** `ConcurrencyProof/MemberPrefixInduction.lean`
carries the family forward from the start, whose machine has no members,
one `stepAt` at a time. The assignment keeps every old pair's launch and
gives each pair a step adds the committed successor. The unended flags of
both ends of a step come from `endedTakesNoStep` and `reaches_from_ended`,
and the source facts at both from `memberFactsRestrict`. A step by another
strand or the host keeps positions (`memberOtherSteps`) and extends a
waiting starter's path. The member's own step uses the ordinary transfer,
whose paused branch builds the `MemberSuspension` with `memberBirths`'s
taken children, or the join transfer from the paused launch; a completed
strand and a starter with an unfinished child take no step.
`memberPrefixInduction` proves `MemberPrefixInduction`, and
`takenMemberStepsDefined_of_transfers` leaves `MemberStepTransfers` and
`MemberJoinTransfers` as the only premises of `TakenMemberStepsDefined`.
The [table check before the proof](https://github.com/Ming-Research/Whitefoot/actions/runs/50814258821/job/156820038337)
reported the missing theorem `memberPrefixInduction`; the
[proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/50814254450/job/156820022390)
accepted it with the standard axiom bound.

**Checked connection.** The [interface check before the change](https://github.com/Ming-Research/Whitefoot/actions/runs/49000435341/job/150715626445)
lacked both projections and the prefix statements. In the
[negative control](https://github.com/Ming-Research/Whitefoot/actions/runs/49000917004/job/150717238681),
forgetting which launch `MemberPrefixFamily.completed` returned gave
a type mismatch at the assigned launch. All twelve contrary assertions
on the scripts failed. The [positive check](https://github.com/Ming-Research/Whitefoot/actions/runs/49001263957/job/150718328248)
passed with the assigned launch and the outcomes above. It checks the
projection to `MemberPrefixesMatch` and the conditional endpoint.

**Restriction to an earlier machine (#1133).** In
[`MemberRestrict.lean`](../../../proof/Whitefoot/ConcurrencyProof/MemberRestrict.lean),
`memberFactsRestrict` appends the suffix from the earlier machine to
the endpoint wherever a premise quantifies over paths. The same launch
and committed step still witness each occurrence. This works even for
an empty suffix or an ended machine. For a host production the suffix
extends the path after the same production step in `RowsStayLocalIn`.

`CoveredIn` needs a separate argument. The endpoint must cover a member's
earlier access unless it classifies that access as object cleanup. The trace
prefix fixes the access and the last preceding event on its strand.
If the endpoint sees cleanup, that event already records a non-receiving
end of life in the earlier trace. Other strands may have run in between.

`Progress.path` first applies from the start to the earlier machine.
Every queued end of life has a zero handle count, and every recorded
end of life has a dead object with zero handles. Applied again along the
suffix, the same lemma preserves that object's kind and dead status at
zero. Thus the earlier lookup identifies the same cleanup root. A program
access at the earlier machine still needs cover at the endpoint, where
all earlier member pairs remain present. Restricting the endpoint's
exclusion of other members' roots to those pairs suffices.
`Machine.markHost_append` preserves the earlier trace when production
marks its new events. The host's termination appends at most the
termination event. Neither step creates a cleanup event.

The [table check before the proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49013971251/job/150759620516)
reported the missing theorem. The [proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/49015436709/job/150764349760)
accepted the original statement and checked the standard axiom bound.

**Birth proof (#1134).** `ConcurrencyProof/MemberBirths.lean` proves
`MemberBirths` directly. `ReachableWellFormed` bounds each non-root
strand id below its origin's start count, so the next id is free,
including when the running frame's origin differs from the strand
executing it. The walk over every kind of step (`StepWalk`) carries the
old keys and each new taken member's record through a step of any
source. Appending the rest of the batch preserves a new child's lookup.
Updating the starter preserves it too because the starter was already
present. The committed successor supplies both endpoints of the child's
zero-step solo execution. The host's production and termination add no
key, so each new taken key comes from a strand's step, as `MemberStart`
requires. At the step in `MemberSite.Occurs` the overlap choice is
taken, and that step adds only taken keys.

The [table check before the proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49013973970/job/150759624696)
reported only the missing `Kernel.memberBirths`. The
[proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/49015644987/job/150764999152)
passed with the statement over strand steps and only the standard Lean
axioms. The statement now covers steps of any source (`stepAt`), and the
proof follows the walk instead of its own case analysis of the step
function.

**Preservation by other steps.** In `ConcurrencyProof/MemberOtherSteps.lean`,
`memberOtherSteps` keeps the existing strand lookup before it asks for
a position. This also covers a starter waiting for children. The step
concerns another strand: a production for the member would need it to
wait at a host call, and the lineage invariant's `Sound.host` says a
strand waiting at one is not a member; the host's termination ends the
execution. `frameRecords` then keeps the lookup. The position gives
running mode even for a completed member. To compare counts and
storage we need to exclude a step by any origin below that member,
including the origin of an in-order frame.

The proof reuses the lineage invariant of #1119, built from the rows
as `memberLineage` builds it. The stepping strand is unfinished
(`Advance.stepping`), and the owner of its running origin is the
longest strand prefix of that origin, so a member prefixing the origin
prefixes the strand. `State.climb` follows the waiting starters from
that strand. A context has only contexts above it, and a starter's
child is either the member itself or below the starter. Reaching the
member as a starter would put it at a join, contradicting running
mode. Thus `frameRecords` leaves the member's counts unchanged.
Restrict the successor's `OutsidePreserves` to the earlier prefix and
apply it to the last step itself to carry conditional storage
agreement from the same launch to the same isolated endpoint.

An unchanged queue can still be filtered against different object
records. The proof's own instance of `StepWalk` keeps, at every
reachable machine, that each release a strand owes is cleanup of a
dead object with zero handles, or one admitted under the strand's
writes while it has not completed; every owed end of life has zero
handles. For that the walk now states both facts at the record it
sets (`ReleasesAdmitted`) and runs an owed step from a record that has
not completed and keeps the strand's reach (`PendingRecord`). Cleanup
persists. An admitted state release could become cleanup only at an
end of life with zero handles. `State.holder` finds the atomic holder
up the starter links, and `HandlesCountedIn` counts its handle at that
step, ruling this out. The argument covers the whole queue, including
releases behind its head. The same object progress carries a frozen
value's unended life back to the earlier machine.

`ConcurrencyProof/MemberPrefixInduction.lean` proves the induction
(`MemberPrefixInduction`, part 5). `MemberPrefixPositions` stays open only
because it still needs the open `MemberJoinTransfers`.

## 8. The table

`theorems.txt` admits `proved THEOREM`, the theorem's type being exactly the
statement, or `open`. A block proves `X_of (h₁ : S₁) … : X` from the
statements it rests on and leaves `X` open, as `inputsDetermineContexts_of`
does; block Z writes `theorem x : X := x_of s₁ …` when the premises are
proved. No row is filled by a conditional proof, so a cycle of conditional
proofs fills nothing, and the table's format does not change. Block Z
(#822) fills the rows that depend on part L1's `ReachableWellFormed`
once that statement (#777) and their other premises are proved.
Proofs that discharge all their premises fill their rows directly. These
include `memberObjectPlaces`, `memberFactsRestrict`, `memberBirths`,
`memberOtherSteps` and `memberPlacesStable`, which composes five proved
statements.
`cleanupTransfers` and the theorems of its clauses and parts fill theirs too.
The rows of `TakenReordersToSerial`, `MemberStepsApart` and `MemberStepsSpare`
are open; `drainedExchanges_of`, `cleanupPremises_of` and `MemberPair.mayPass`
are conditional and fill none.
Block A groups the rows of part L12 by block under comment lines that
name each block's item and file, as part L9's rows are grouped.
