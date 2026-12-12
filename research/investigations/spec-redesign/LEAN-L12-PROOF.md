# Part L12's proofs: what the statements need before they can be proved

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
| `foreignBinding` | `StartedStrandIsolated`, `ChapterTwelveRaceFree` | A row may name any place, so a strand writes a binding of another strand's activation with no reference passed; `StartArgsAreValues` does not exclude it | A premise that a row names only its activation's bindings and what references it holds reach (`RowsStayLocal`, section 3), which part L4 gives |
| `markRelease` | `PermissionKeepsInOrder` (a) | The machine's copy of a marked cell holds the mark's value; a return that leaves a binding holding a value whose release does work is not defined, so a taken member that marks with such a value never returns | `Family.Lawful` of a mark asks that its constant's release does no work; an operation's carrier likewise |
| `hostBetween` | `PermissionKeepsInOrder` (b) | `MemberReordering` and `HostOrderAdmits` exchange only adjacent entries of two members, so two members' entries with another strand's entry between them never change places | Both exchange an entry of a member of a taken site with an adjacent entry of any origin outside that member (section 3) |
| `laterMemberState` | `NonCompletingIteration` | A later member of a site in an atomic statement's block writes the held state, which the store keeps; the statement asks every object's state to be the in-order one | The states compared are those of objects no strand holds and no late member created |
| `guardClaimed` | `GuardChangesOnlyByWrites` | A strand that waits because another statement holds its object is in the same stop as one that waits at a false guard, and a claim made meanwhile makes it read again after a step that makes no access | A premise that each word the guard read has the claim count it was read at |
| the rows of the fixtures | `CellsLawful` and every statement that takes it | `AccRow.Lawful` asks the laws over every value of `Owned`; a row of the operation table has them at one type [OP-17], so no fixture row is lawful and the premise is not the rule's | `AccRow.Lawful` over a carrier, the values of the cell's type, closed under the row |
| `readOnlyRelease` | `ReadOnlyNeverWrites` | A row may copy a handle with no share, so releasing both copies ends the object's life inside the statement, and the release that end of life owes consumes the state | A premise that the object lives after the step; with part L4's count of handles the object lives while a statement holds it |
| `twoStuckSites` | `NonCompletingIteration` | `late` admits only later members of the one site the statement names; a second site with a member that does not complete has late host effects too | `late` admits `AfterIncomplete`, as `HostEffectsFollowSharedState` does |
| `memberEnds` | `NonCompletingIteration` | `Control.waits` does not list the step that ends the execution, so `SitesFaithful` lets a permitted member take it; after a member that does not complete it ends an execution that in order never ends | `Control.waits` lists `Control.endExecution`, the end being a waiting host call [HOST-2]; item 494's branch makes the same edit |
| `lateRelease` | `NonCompletingIteration` as this table proposes to correct it at `laterMemberState` | A later member that received an object's one handle ends it, and the object's state is released, though no strand holds the object and no late member created it | The states compared are those of objects no strand holds, that no late origin created and none of whose handles a late origin ended |
| `shortOrder` | `PermissionKeepsInOrder` (b), `HostEffectsFollowSharedState` | An order of the inputs with no entry left gives every strand its turn, so an execution may take more ordered effects than the order names; `MemberReordering` exchanges entries and adds none, and under the one-entry order no execution that overlaps nothing takes the first member's host effect | The three simulation statements and the reordering piece take `OrdersCover env m`, which EXEC-7 gives (the inputs of an execution are exactly these orders) and `InputsDetermineContexts` already takes |
| `terminatedLocal` | `PermissionKeepsInOrder` (b), `SerialMatchesInOrder` (b) | The host terminates the execution once a count of host effects has taken effect, whatever the strands hold; taken, both members of `localWrite` complete and the host terminates before the starter's join, which would drop their activations, while executed in order each member's activation goes at its return, so no final that overlaps nothing holds the same store | The statements that start from an execution of the permitted choice, and the pieces through `TakenFaithful`, take `¬ HostTerminated m`; no statement yet says what overlap permission promises of an execution the host terminates, and an observation of part L6 asks part L12's owner for one, with this case and `terminatedHosts` as its witnesses |
| `terminatedHosts` | `NonCompletingIteration`, `HostEffectsFollowSharedState`, `TakenReordersToSerial` | The termination's count includes the second member's host effect, taken while the first member, which the termination then cuts short, has not taken its own; executed in order the first member executes first, so every execution that overlaps nothing and has ended holds the first member's host event, which no history of the taken execution merged with late host events holds | the same |

No instance is a fault of chapter 12's text: each is a premise the model's
statement left out, or, for `markRelease`, a place where the machine holds
more than WAIT-2 line 4 says (the copy "records whether the member marked the
cell"), or, for `memberEnds`, a waiting step the model's list left out.

Block A made each correction the table proposes, and each instance's probe
asserts what the corrected statement gives of it: the corrected premise's
decidable form is false on the instance, or the corrected conclusion holds of
it. `markRelease` was settled by correcting the machine to WAIT-2 line 4: a
member's copy of a cell records its contributions or its mark for the join
and is no value its return leaves behind (`Store.held`), so the taken choice
ends as the one that overlaps nothing does. The table and section 2 name the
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
- `ChapterTwelveRaceFree`: a start may pass a copy of a handle that no share
  counted; the starter then ends the object's life while the started context
  reads its value. Instance `uncountedStart`; the count of handles on the
  store (`HandlesCountedIn`) excludes it.
- `PermissionKeepsInOrder` (b) and the two statements after it compare an
  execution of the taken choice with one that overlaps nothing; a step of a
  strand outside the site that conflicts with two members' accesses (possible
  only for code `RowsStayLocalIn` or the count of handles excludes) gives a
  taken execution no in-order execution matches. They need the premises
  `ChapterTwelveRaceFree` takes, or that the taken execution's trace has no
  race. Instance `outsiderBetween`; the three statements take the premises
  `ChapterTwelveRaceFree` takes.

## 3. The corrected premises

Block A made these corrections. `StepsFaithful` gathers the four facts an
execution gives of its own steps (`CoveredIn`, `SitesFaithfulIn`,
`RowsStayLocalIn`, and `HandlesCountedIn` at every machine it passed), and
`LEAN-L12.md`'s table of premises lists each premise with the part that gives
it. Each has a decidable form that `proof/Fixtures/ConcurrencyPremises.lean`
checks true of the accurate scripts at every machine an execution passes
through, under both choices.

**The cover is a fact of one execution.** A premise over every execution of
one choice cannot be discharged by an induction on the length of an
execution, which is how part L14 will compose the effect cover (L6) with
this part: the cover of step n+1 needs the separation of the first n steps.
So the statements take the cover of the trace they speak of:

```lean
/-- Storage of member `y`'s own: a binding of an activation an origin under
`y` began, or the root of an object such an origin created. -/
def OwnRoot (y : StrandId) : Root → Prop
  | .binding (o, _) _ => y <+: o
  | .state (o, _) | .frozen (o, _) | .word (o, _) => y <+: o
  | .constant _ => False

def AccessCovered (V : Views Q) (den : Denotes Q) (m : Machine P) (y : StrandId) (k : MemberKey)
    (a : Access) : Prop :=
  OwnRoot y a.place.root ∨
    ∃ u ∈ ((V k.origin k.site).member k.index).accesses,
      (a.writes = true → u.use.writes = true) ∧
      (u.place = none ∨ ∃ q x, u.place = some q ∧ den k.origin k.site k.index q x ∧
        x.covers a.place = true ∧
        ∀ y' k', (y', k') ∈ m.members → k'.origin = k.origin → k'.site = k.site → ¬ OwnRoot y' x.root)

def CoveredIn (V : Views Q) (den : Denotes Q) (m : Machine P) : Prop :=
  ∀ e a y k, e ∈ m.trace.toList → e.kind = .access a → (y, k) ∈ m.members → y <+: e.origin →
    AccessCovered V den m y k a
```

`AccessCovered` is the cover of one access, which the premise of
`TakenMemberStepsDefined` (section 4) also reads.

A taken member's access under a listed cell reaches its copy, a binding of
its own activation, so it is `OwnRoot`. `SitesFaithfulIn` drops `.inOrder`
from its two `Reaches`: it is a fact of the code's rows, whatever the choice.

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

**Rows name what their activation holds.** As first proposed here,
`RowsStayLocal c` spoke of every point, activation, store and reach; by the
paragraph above part L4 cannot give that. It is restated of each step taken
(`RowsStayLocalIn`):
for every machine the execution left and the strand whose row it executed
there, the places the row's accesses and control name, and the places every
reference it writes or passes selects, are bindings of the frame's
activation, places a reference held by a binding of that activation selects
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
give the count in the store. For the fragment admitted by `controlMatches`,
[block H](LEAN-L4.md#block-hs-parts) proves `Realized.CountHandles` in
`countHandles_of_suspended` (item 1038). Its conclusion supplies
`StepsFaithful.counted` without assuming race freedom. It takes reachable
machine and frame agreement facts, including `SuspendedFramesAgree` for
return destinations, and L2's `RowsKeepHandles` and `ExitsWalkTheirType`.
The proof uses the fragment's bound of one handle per object. Sharing
existing objects and starting strands are outside this fragment.

**Separation at a certified loop.** Part L10 merged after this note was
first written (PR693): `SeparationSound` now takes the views and admits the
relations of a certificate's steps only at the site of the loop that carries
the certificate, and `CertificateGivesDisjointness` reads it so. The
corrected statements take it in that form.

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
overlapping nothing from the machine its site's step started it in, takes no
step that is not defined and makes only accesses its view covers. It is a
fact of the code and the derivation at the sites the execution at hand
passed, not of every machine the code may reach: the derivation's facts hold
of a site's store only where the steps before it have no race, so parts L4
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
trace holds, while a step that is not defined holds none. Item 917 is that
block (section 7), and item 822's condition, every row of the chapter
filled, leaves this row out.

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
`proof/Whitefoot/theorems.txt`; all are open today. Sizes are Lean lines,
estimated from `StepShape.lean` (103 lines for one case split over the step
function) and `Determinism.lean`; they are guesses. "As written" is the
statement before block A's correction; section 1 gives each correction.

| Statement | As written | Route | Rests on | Size |
| --- | --- | --- | --- | --- |
| `AccumulationAnyTree` | true; restated over the carrier | a tree's value is the fold of its leaves; a fold is invariant under `Perm` by associativity and commutativity | nothing | 120 |
| `CertificateGivesDisjointness` | true | `firstOverlapping = none` gives `pairOk` of every pair; `SeparationSound` | nothing | 80 |
| `NoLinearSelfHandle` | true | induction on `HoldsHandle` gives an owned part of `ty o` that is a handle to `ty h` (`TypeTable.Closed` for the step); `shareTypes` refuses it at `h = o` | nothing | 120 |
| `GuardHoldsAtEffect` | true | the events of each step (frame lemmas); only the point of `atomicStep` emits `atomicEffect`; invariant `seen.length ≤ h.words.length` | nothing | 250 |
| `GuardChangesOnlyByWrites` | false (`guardClaimed`) | frame lemmas: another strand's step leaves this strand, the store at the test's reads and the words' claim counts | `RowsStayLocalIn` or a not-stuck premise | 400 |
| `ReadOnlyNeverWrites` | false (`readOnlyRelease`) | every write of a step is admitted under `Strand.writes`, the creation's and the end of life's roots apart; held objects exist; fresh identities | `ReachableWellFormed` | 400 |
| `FrozenNeverChanges` | true | root frame lemma; a frozen root admits reads only; `live` never returns to true; fresh identities | `ReachableWellFormed` | 300 |
| `AtomicExclusive` | true | invariant: a member that has not completed has a starter that is joining it and whose reach it copied; a holder's id prefixes its members' | `ReachableWellFormed` | 500 |
| `StartedStrandIsolated` | false (`foreignBinding`) | the reference invariant of section 3 | `RowsStayLocalIn` (L4) | 700 |
| `PermissionSeparates` | false (`coverGap`, `ownGap`) | with `CoveredIn`: own storage of two members is apart by their origins; own against a view place by the last clause; two view places by `SeparationSound` and the site's permission; an accumulating pair cannot occur, a taken member's access under a listed cell being redirected | `ReachableWellFormed` | 700 |
| `ChapterTwelveRaceFree` | false (the same, `foreignBinding`, handles) | by the root of the two accesses: bindings by isolation, `PermissionSeparates` and the start and join orders; states by `AtomicExclusive` and the order from a statement's completion to the next statement's point; frozen values and words by the count of handles and the order from a handle's end to the end of life | `HappensBeforeStrict` (proved), `ReachableWellFormed`, L4's two premises | 1,500 |
| `PermissionKeepsInOrder` | (a) false (`markRelease`), (b) false (`hostBetween`, `shortOrder`, `terminatedLocal`) | section 6 | `ReachableWellFormed`; the commuting lemma, which `StepsCommute` also needs | 5,000 with the two below |
| `HostEffectsFollowSharedState` | false (`shortOrder`, `terminatedHosts`) | the same simulation, on every prefix | the same | |
| `NonCompletingIteration` | false (`laterMemberState`, `twoStuckSites`, `memberEnds`, `terminatedHosts`) | the same simulation, at a final execution | the same | |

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
   step by step. The relation holds the stores equal apart from the listed
   cells and the members' activations kept until the join; a listed cell's
   in-order value is the row applied to its value at the site and the copies
   of the members so far (`CellsAccumulate` for the member's steps,
   `accumulationRecombines` and `markRecombines` at the join). Direction (a)
   is this piece alone: it needs no cover, only `SitesFaithfulIn`,
   `CellsAccumulate` and `CellsLawfulIn`, which also asks that a listed
   operation cell hold a value of its type at the site.
2. **Reordering, to a serial execution and then the late steps.** An
   execution of the taken choice whose trace is covered and has no race is
   rearranged, by exchanging adjacent steps that do not depend on each
   other, into a serial execution followed by steps only of origins after a
   member that has not completed (`AfterIncomplete`, read at the
   execution's last machine): the late steps. Two steps do not depend on
   each other when they make no conflicting accesses (`PermissionSeparates`,
   race freedom) and neither is started or joined by the other.
3. **Late steps.** The late steps change nothing the three conclusions
   compare: they do not end the execution, they add to the history only
   host events of late origins, and they change the state of no object that
   no strand holds, that no late origin created and none of whose handles a
   late origin ended. Proved from the frame lemmas, the cover and the
   invariants.

This note first gave two halves, the second saying that a taken execution is
reordered into a serial one that holds the same state. That is false where a
member does not complete: in the accurate fixture `stuckMember` the first
member is stuck and the second writes its part
(`proof/Fixtures/Concurrency.lean`, the guards after it), and no serial
execution holds that write, the second member taking no step in one. Reading
"serial" as "each member's steps together" instead moves the fault into the
first piece, since in order the second member never executes. With every
member complete there is no late step, so direction (b) of
`PermissionKeepsInOrder` is pieces 1 and 2; `HostEffectsFollowSharedState`
and `NonCompletingIteration` take `late` to be the host events of the late
steps, and piece 3 gives their other clauses. `memberEnds` and `lateRelease`
(section 1) are the instances for piece 3's first and third clause.

**As the library states them.** `ConcurrencyLemmas.lean` states the pieces as
`SerialMatchesInOrder` (piece 1, directions (a) and (b)),
`TakenReordersToSerial` (piece 2) and `LateStepsLeave` (piece 3). They share
two structures. `TakenFaithful` holds the premises of the three simulation
statements together with the race freedom `ChapterTwelveRaceFree` gives of
them. `Rearranged c env env' m m₁ m₂` is what piece 2 gives and pieces 1 (b)
and 3 take: `env'` keeps `env`'s choice and reorders only taken members'
places in the orders (`MemberReordering`); a serial execution under `env'`,
each step of an origin that is not `AfterIncomplete` at the machine it is
taken from (`SerialReaches`), reaches `m₁`; late steps, each of an origin
`AfterIncomplete` at `m` (`LateReaches`), reach `m₂`; `m₂` holds what `m`
holds (`Machine.Matches`: the end, the store, the members, which strands
completed and which objects a statement holds); and `m`'s history comes to
`m₂`'s as `HostOrderAdmits` allows. Piece 2 also gives, where `m` is final,
that after the serial part no strand that is not late has a step
(`NoSerialStep`), from which piece 1 (b) gives a final execution that
overlaps nothing. `ConcurrencyProof/Observables.lean` proves the three
simulation statements from the pieces and `ChapterTwelveRaceFree`
(`permissionKeepsInOrder_of`, `hostEffectsFollowSharedState_of`,
`nonCompletingIteration_of`): where every member completed no origin is late,
so the late steps are none (`LateReaches.eq_of_none`); otherwise piece 3's
`late` host events, merged into the in-order history (`Merge.along`), are the
statements' `late`. The fixtures decide each piece and the three statements
at every final of the accurate scripts, `stuckMember` and `lateRelease`
among them, under orders that name the effects (`piecesHold`,
`proof/Fixtures/ConcurrencyLemmas.lean`).

**The exchange.** Under one environment two steps that each make an effect
the inputs order are never both in turn, and `Machine.Same` holds the two
external histories equal, so the exchange of two members' host effects is
neither a pair of steps of one environment nor an equality of
`Machine.Same`. The exchange lemma is therefore stated under the environment
with every order open (`Env.unordered`, which part L1's `Good` uses; an
order with no entry left gives every strand its turn, `namesNext`), with an
equivalence that holds the same state and relates the two histories by the
one exchange `HostOrderAdmits` allows. It has two forms: two steps of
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
source, its events and whether it evaluates a guard; two labels are
independent (`StepLabel.Independent`) when their sources concern different
strands (`StepSource.concerns`), no
two of their accesses overlap with a write or consumption, neither starts or
joins the other's strand or ends the execution, they name no object both
unless each only adds a handle, and where one evaluates a guard the other
claims no word. The equivalence is `Machine.Alike`: the same value at each
root, the same activations, objects, walks, strands, counts and members, the
same end and counts of ordered effects, and each strand's events alike
(`EventsAlike`: the same events, the roots a scope's end names in any order,
since the order a store lists an activation's roots follows the order they
were written). It relates the histories strand by strand; the order of host
events across strands is the order of the labels, which the rearrangement
changes only by `Swaps` of adjacent independent labels. Block M2 shows that
the serial order needs only exchanges that move a taken member's step past an
adjacent step outside that member, which `HostOrderAdmits` allows when their
accesses do not conflict (inferred, no proof written).

`StepsCommute` does not follow from the first form alone. Beyond it, it needs
(inferred, no proof written): that two steps of different strands both allowed
under one environment whose orders cover the machine are independent, their
accesses by `SafeRuns`'s race freedom and their uses of one object by the
orders, the order of shared effects and each object's order of handle ends
giving at most one of them the turn; an argument of its own for a guard's
evaluation beside another strand's claim, which `StepLabel.Independent` calls
dependent and which both may be allowed, the evaluation making no ordered
effect; unique keys of roots, strands, objects and origins, which
`ReachableWellFormed` is to give, to read `Machine.Same` from `Machine.Alike`;
and equal histories, which hold because at most one of the two steps takes a
host effect under covering orders. Item 779 decides whether it takes the
exchange statements as premises.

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
form is then fixed by a proof that uses it. Block M2 instantiates it and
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

The ends of two handles of one object by two strands do not exchange as
steps: the strand that ends the last one owes the end of life. Part L1 met
this (`research/investigations/l1-determinism/README.md`, question 5). The
serial piece could compare machines up to which strand owes an end of life,
or the reordering could keep the relative order of handle ends of one
object. Block A took the second: `StepLabel.Independent` makes two steps that
name one object dependent unless each only adds a handle, so the rearrangement
never exchanges two ends of one object's handles, and the reordered order of
each object's handle ends is the given one. A guard of
`proof/Fixtures/ConcurrencyLemmas.lean` shows on `frozenLastHandle` that the
two orders of two such ends reach machines that are not alike.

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
written at once edit no adjacent lines. A block proves
`x_of (h₁ : S₁) … : X` from the statements the column "May take as premises"
names and leaves `X` open (section 8).

| Block | Item | File | Proves | May take as premises | Splits the step function |
| --- | --- | --- | --- | --- | --- |
| A | 514 | `Concurrency.lean`, `ConcurrencyLemmas.lean`, `Rearrange.lean`, `ConcurrencyProof/Observables.lean` | the corrected statements of sections 1 and 2, each with its instance first; `AccumulationRecombines`, `MarkRecombines` and `AccumulationAnyTree` over a carrier; the shared statements below, each decided on the fixtures; `frameWrites_of`, `frameRecords_of` and `frameRepeats_of`; `Confluence.Exchanges.rearrange` and `exchanges_of`; `permissionKeepsInOrder_of`, `hostEffectsFollowSharedState_of` and `nonCompletingIteration_of` | the three pieces and `ChapterTwelveRaceFree`, for the three simulation statements; the exchange statements, for `exchanges_of` | no |
| S | 823 | `ConcurrencyProof/Judgments.lean` | `CertificateGivesDisjointness`, `NoLinearSelfHandle`, both proved (PR708) | nothing | no |
| F1 | 824 | `ConcurrencyProof/FrameRows.lean` | `FrameWritesRows`, `FrameRecordsRows`, `FrameRepeatsRows`: the steps of the class of rows, a row that goes on, calls, returns, makes a host call, takes an input or ends the execution, and a strand at a host call | nothing | yes |
| F2 | 825 | `ConcurrencyProof/FrameObjects.lean` | `FrameWritesObjects`, `FrameRecordsObjects`, `FrameRepeatsObjects`: creation, share, close, scope exit, the beginning and end of an atomic statement, an owed release or end of life, and the steps of a begun statement | nothing | yes |
| F3 | 826 | `ConcurrencyProof/FrameSites.lean` | `FrameWritesSites`, `FrameRecordsSites`, `FrameRepeatsSites`: an overlap site under either choice, a start, a join, and the step of a strand that is joining | nothing | yes |
| I | 827 | `ConcurrencyProof/Invariants.lean` | `MembersJoinedByStarter`, `HolderPrefixesMembers`, `ReferencesStayInContext`, `HeldObjectsLive` | `FrameWrites`, `FrameRecords`, `FrameRepeats`; `ReachableWellFormed`, `CreationFresh` (part L1) | yes |
| G1 | 828 | `ConcurrencyProof/Guards.lean` | `GuardHoldsAtEffect`, `GuardChangesOnlyByWrites` | the frame statements | yes |
| G2 | 829 | `ConcurrencyProof/Holding.lean` | `ReadOnlyNeverWrites`, `FrozenNeverChanges`, `AtomicExclusive` | the frame statements, the invariants, `ReachableWellFormed` | yes |
| R1 | 830 | `ConcurrencyProof/Separation.lean` | `StartedStrandIsolated`, `PermissionSeparates` | the frame statements, the invariants, `ReachableWellFormed` | no (inferred) |
| R2 | 831 | `ConcurrencyProof/RaceFree.lean` | `ChapterTwelveRaceFree` | `StartedStrandIsolated`, `PermissionSeparates`, `AtomicExclusive`, `FrozenNeverChanges`, the invariants, `ReachableWellFormed`; `HappensBeforeStrict` is proved | no (inferred) |
| X | 832 | `ConcurrencyProof/Exchange.lean` | `StepsExchange`, `StepsExchangeDiamond`, `AlikeRespectsSteps`, `OrdersReadBack` | the frame statements, the invariants | no (inferred) |
| M1 | 833 | `ConcurrencyProof/Serial.lean` | `SerialMatchesInOrder` (piece 1) | the frame statements, the invariants, `ReachableWellFormed` | yes |
| M2 | 834 | `ConcurrencyProof/Reorder.lean` | `TakenReordersToSerial` (piece 2), through `Confluence.Exchanges.rearrange` and `exchanges_of`, and `LateStepsLeave` (piece 3) | `StepsExchange`, `AlikeRespectsSteps`, `OrdersReadBack`, the frame statements, `SerialMatchesInOrder`, `PermissionSeparates`, `ChapterTwelveRaceFree`, the invariants | no (inferred) |
| Z | 822 | `ConcurrencyProof/Theorems.lean` | each statement's theorem from the blocks' theorems, the whole frame statements by `frameWrites_of`, `frameRecords_of` and `frameRepeats_of`, the three simulation statements by block A's theorems, and the table's rows but `TakenMemberStepsDefined`'s | every statement above, each proved by then | no |

`TakenMemberStepsDefined` (section 4) is item 917's: item 839 amended PAR-1
and gave it its premise, `ObligationsSound`, and it stays open under its own
comment line in `theorems.txt` until item 917's simulation, which follows a
taken member's steps by the member run alone and in order, proves it. Item
917 has no file under `ConcurrencyProof/` yet.

**How the frame lemmas divide.** A strand's step is not only a row's
control: `stepStrand` also steps by an owed release or end of life and by
the modes of a strand that is joining, at a host call or in a begun atomic
statement. Block A defines one total classification of a strand's step into
the three classes above (`stepClass`, into `StepClass`), a Lean `match` with
no catch-all arm over the pending entry, the mode and the row's control
(`Control.stepClass`, `Pending.stepClass`), so that a constructor part L6's
model adds does not compile until it has a class. Each frame statement is
written at a class (`FrameWritesFor`, `FrameRecordsFor`, `FrameRepeatsFor`),
with a part for each class, a closed `Prop` of its own that F1, F2 or F3
proves alone and the table lists; block A proves in `ConcurrencyLemmas.lean`
that the three parts give the whole statement (`frameWrites_of`,
`frameRecords_of`, `frameRepeats_of`), which splits the class and not the
step function. The blocks that take a frame lemma as a premise take the
whole statement: `FrameWrites`, `FrameRecords` or `FrameRepeats`.

Item 835 is the delivery of F1 to F3 and proves nothing of its own. A
starts now, and S has merged (PR708); Z starts when the other blocks have
merged and item 777 has proved `ReachableWellFormed`. A block whose proof splits the step function
by cases starts after A and part L6's model have merged: F1, F2, F3, I, G1,
G2 and M1, by the routes of section 5. The column "Splits the step function"
says which. With the shared statements written, X, R1, R2 and M2 take as
premises only statements, each of which the table above names, and none of
them a step of `stepStrand`: they prove by those statements (inferred: no
proof of them is written), so they need only A, and part L6's two host steps
then come to them as added cases of an induction over `Reaches`. The names in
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
call.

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
and `lateRelease` among them. F1 to F3 prove them by cases over the
controls.

**Shared with part L1.** Items 777, 778 and 779 have had no run on
2026-12-07 and each splits the step function by cases. The frame lemmas are
the ones `StepsCommute` (item 779) needs; what it needs beyond block X's
exchange lemma is in section 6 ("The exchange"). The items of part L1 may
then take these statements as premises instead of proving their own.

**What part L2 does not give yet.** Part L2 merged on 2026-12-07 (PR684) with
the construct table's rows running on the machine. No row gives an overlap
site, a start or an atomic statement (`proof/Whitefoot/Rows.lean`: "an atomic
statement waits for part L12"; `LEAN-L2.md`, the rows waited for), so
`SitesFaithfulIn`, `CellsAccumulate` and `StartArgsAreValues` are met by the
fixture scripts alone, and the accurate scripts of
`proof/Fixtures/Concurrency.lean` are the evidence block A has that a
corrected premise is not too strong.

## 8. The table

`theorems.txt` admits `proved THEOREM`, the theorem's type being exactly the
statement, or `open`. A block proves `X_of (h₁ : S₁) … : X` from the
statements it rests on and leaves `X` open, as `inputsDetermineContexts_of`
does; block Z writes `theorem x : X := x_of s₁ …` when the premises are
proved. No row is filled by a conditional proof, so a cycle of conditional
proofs fills nothing, and the table's format does not change. The rows of
part L12 are therefore filled only after part L1's `ReachableWellFormed` is
proved, which is item 777's: filling them is block Z's, item 822. Block A
groups the rows of part L12 by block under comment lines that name each
block's item and file, as part L9's rows are grouped.
