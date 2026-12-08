# Part L12's proofs: what the statements need before they can be proved

Item 514 (P12) proves the statements part L12 wrote in
`proof/Whitefoot/Concurrency.lean` (`LEAN-L12.md` describes the part). This
note records what a reading of the model and ten machine-checked instances
showed before any proof was written: which statements are false as written
and why, the corrected premises proposed, the route of each proof, and how
the work divides. It is a research record on the day it names (2026-12-07);
proposals are marked as such, and it is deleted with `spec/next/` at the
switch.

## 1. Instances the statements do not hold of

`proof/Fixtures/ConcurrencyCounterexamples.lean` holds each instance with
`#guard`s that decide, on the machine, that the instance meets the premises
its statement takes and not its conclusion. The first eight were checked by
the `proof` check of 72f780aa2 (run 47962315831); the last two by the `proof`
check of the commit that adds this note.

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

No instance is a fault of chapter 12's text: each is a premise the model's
statement left out, or, for `markRelease`, a place where the machine holds
more than WAIT-2 line 4 says (the copy "records whether the member marked the
cell").

## 2. Faults read from the definitions, with no instance yet

Each is inferred from the code; block A (section 6) writes the instance
before it changes the statement.

- `SitesFaithful` quantifies over executions that overlap nothing, like
  `Covered`. A site inside a later member of a taken site whose earlier
  member never returns is reached only when taken, so its listed cells and
  its waiting steps are unconstrained there.
- `GuardChangesOnlyByWrites`: a return ends an activation with no access, so
  a guard whose test reads a binding of another strand's callee activation
  is not defined after that return, where the statement concludes that the
  strand waits. `RowsStayLocal` excludes it.
- `PermissionKeepsInOrder` (a): `reduceCell` is not defined when a listed
  operation cell holds no value at the join, though in order a cell no member
  touches is never read; and a copy of an operation cell is a binding of the
  member's activation, so its value's release must do no work.
- `ChapterTwelveRaceFree`: a start may pass a copy of a handle that no share
  counted; the starter then ends the object's life while the started context
  reads its value. Part L4's count of handles excludes it.
- `PermissionKeepsInOrder` (b) and the two statements after it compare an
  execution of the taken choice with one that overlaps nothing; a step of a
  strand outside the site that conflicts with two members' accesses (possible
  only for code `RowsStayLocal` or the count of handles excludes) gives a
  taken execution no in-order execution matches. They need the premises
  `ChapterTwelveRaceFree` takes, or that the taken execution's trace has no
  race.

## 3. The corrected premises (proposals; block A checks each on the fixtures)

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

def CoveredIn (V : Views Q) (den : Denotes Q) (m : Machine P) : Prop :=
  ∀ e a y k, e ∈ m.trace.toList → e.kind = .access a → (y, k) ∈ m.members → y <+: e.origin →
    OwnRoot y a.place.root ∨
    ∃ u ∈ ((V k.origin k.site).member k.index).accesses,
      (a.writes = true → u.use.writes = true) ∧
      (u.place = none ∨ ∃ q x, u.place = some q ∧ den k.origin k.site k.index q x ∧
        x.covers a.place = true ∧
        ∀ y' k', (y', k') ∈ m.members → k'.origin = k.origin → k'.site = k.site → ¬ OwnRoot y' x.root)
```

A taken member's access under a listed cell reaches its copy, a binding of
its own activation, so it is `OwnRoot`. `SitesFaithful` drops `.inOrder`
from its two `Reaches`: it is a fact of the code's rows, whatever the choice.

**Rows name what their activation holds.** `RowsStayLocal c`: for every
point, activation, store and reach with no redirect, the places a row's
accesses and control name, and the targets of the references it writes or
passes, are bindings of that activation, places under the target of a
reference a binding of that activation holds, or roots that are no binding.
It is a fact of each row alone, which part L4 proves from REF-1. With
`StartArgsAreValues` it gives the invariant behind `StartedStrandIsolated`:
every reference a binding of a context's activations holds, and every
destination a frame of its strands holds, targets a binding of that
context's own activations or no binding.

**Handles are counted.** `HandlesCountedIn m`: each object's count of
handles is the number of handle values of it the store holds plus the
statements on it that have begun and not completed. Part L4 gives it (a
handle is copied only by a share). `ChapterTwelveRaceFree` takes it of every
machine the execution passed through.

**Orders and histories.** `MemberReordering` and `HostOrderAdmits` exchange
adjacent entries `a`, `b` when one executes for a member of a taken site and
the other's origin is neither under that member nor a prefix of the member's
origin, and, for histories, the two events' accesses do not conflict.

**Laws at a type.** `AccRow.Lawful r T`: `T` holds the identity and is closed
under the row; the laws hold on `T`; no value of `T` has release work.
`AccumulationRecombines`, `MarkRecombines` and `AccumulationAnyTree` take
their values in `T`; the two proofs adapt.

**A premise is added only where a rule gives it.** The model states the
rules' own sentences, so each premise above names the rule sentence that
gives it, and where none does the machine is corrected to the rule's words
instead. `markRelease` is the case to settle: PAR-4 and WAIT-2 line 4 put no
condition on the type of a mark ("the copy records whether the member marked
the cell"), so either a rule gives that a mark's value has no release work (a
value that reads no storage, by the rules of constants), or the machine's
copy of a mark holds a flag and not the mark. A premise neither a rule nor a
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
The witness is independent of the compiler; whether the implemented checker
grants this permission has not been run. Chapter 12's statements do not say
that a taken member takes no step that is not defined; part L14's SAFE-1
needs it, and it is false until the rule asks that each member's obligations
hold in the state before the first member without the earlier members'
postconditions. This is reported as an observation for an item of its own;
block A adds the statement (`TakenMemberStepsDefined`, open) with its premise
named, so the gap stays visible in the table.

The active specification reads the same way (read on 2026-12-07, not run).
Its PAR-1 permits two adjacent statements by their paths alone and then says
"every partial operation in the window has already been discharged by its
owning static Goal"; its HOST-1 lets an overlapped statement run "while an
earlier independent statement has not completed or never completes". With two
calls, `call check(n); call use(A, n);`, where `use` requires `n < 10` and
that requirement is proved from `check`'s postcondition, the second call
would run with its requirement false.

The gap and `coverGap` are one fact seen twice: a premise or a proof that
holds of a member only after the members before it returned says nothing of
that member when the site is taken. `CoveredIn` (section 3) is therefore a
premise part L14 can give of a late member only under the corrected rule.

## 5. Each statement

"Rests on" names statements of other parts by their names in
`proof/Whitefoot/theorems.txt`; all are open today. Sizes are Lean lines,
estimated from `StepShape.lean` (103 lines for one case split over the step
function) and `Determinism.lean`; they are guesses.

| Statement | As written | Route | Rests on | Size |
| --- | --- | --- | --- | --- |
| `AccumulationAnyTree` | true; restated over the carrier | a tree's value is the fold of its leaves; a fold is invariant under `Perm` by associativity and commutativity | nothing | 120 |
| `CertificateGivesDisjointness` | true | `firstOverlapping = none` gives `pairOk` of every pair; `SeparationSound` | nothing | 80 |
| `NoLinearSelfHandle` | true | induction on `HoldsHandle` gives an owned part of `ty o` that is a handle to `ty h` (`TypeTable.Closed` for the step); `shareTypes` refuses it at `h = o` | nothing | 120 |
| `GuardHoldsAtEffect` | true | the events of each step (frame lemmas); only the point of `atomicStep` emits `atomicEffect`; invariant `seen.length ≤ h.words.length` | nothing | 250 |
| `GuardChangesOnlyByWrites` | false (`guardClaimed`) | frame lemmas: another strand's step leaves this strand, the store at the test's reads and the words' claim counts | `RowsStayLocal` or a not-stuck premise | 400 |
| `ReadOnlyNeverWrites` | false (`readOnlyRelease`) | every write of a step is admitted under `Strand.writes`, the creation's and the end of life's roots apart; held objects exist; fresh identities | `ReachableWellFormed` | 400 |
| `FrozenNeverChanges` | true | root frame lemma; a frozen root admits reads only; `live` never returns to true; fresh identities | `ReachableWellFormed` | 300 |
| `AtomicExclusive` | true | invariant: a member that has not completed has a starter that is joining it and whose reach it copied; a holder's id prefixes its members' | `ReachableWellFormed` | 500 |
| `StartedStrandIsolated` | false (`foreignBinding`) | the reference invariant of section 3 | `RowsStayLocal` (L4) | 700 |
| `PermissionSeparates` | false (`coverGap`, `ownGap`) | with `CoveredIn`: own storage of two members is apart by their origins; own against a view place by the last clause; two view places by `SeparationSound` and the site's permission; an accumulating pair cannot occur, a taken member's access under a listed cell being redirected | `ReachableWellFormed` | 700 |
| `ChapterTwelveRaceFree` | false (the same, `foreignBinding`, handles) | by the root of the two accesses: bindings by isolation, `PermissionSeparates` and the start and join orders; states by `AtomicExclusive` and the order from a statement's completion to the next statement's point; frozen values and words by the count of handles and the order from a handle's end to the end of life | `HappensBeforeStrict` (proved), `ReachableWellFormed`, L4's two premises | 1,500 |
| `PermissionKeepsInOrder` | (a) false (`markRelease`), (b) false (`hostBetween`) | section 6 | `ReachableWellFormed`; the commuting lemma, which `StepsCommute` also needs | 5,000 with the two below |
| `HostEffectsFollowSharedState` | true as far as read | the same simulation, on every prefix | the same | |
| `NonCompletingIteration` | false (`laterMemberState`, `twoStuckSites`) | the same simulation, at a final execution | the same | |

`AccumulationRecombines` and `MarkRecombines` are proved; their statements
change with the carrier.

## 6. The simulation statements

The three statements compare an execution of a permitted choice with one
that overlaps nothing. The difference between the two machines is at a taken
site: the members are strands with copies of the listed cells, where in
order they are frames on the starter's strand that access the cells
themselves. Origins, counts, activation and object identities are the same
by construction (`Frame.origin`). The proof has two halves.

1. **Serial.** An execution of the taken choice in which, at every taken
   site, a member takes its first step only after the member before it
   completed, and an execution that overlaps nothing, simulate each other
   step by step. The relation holds the stores equal apart from the listed
   cells and the members' activations kept until the join; a listed cell's
   in-order value is the row applied to its value at the site and the copies
   of the members so far (`CellsAccumulate` for the member's steps,
   `accumulationRecombines` and `markRecombines` at the join); traces agree
   by origin and kind. Direction (a) is this half alone: it needs no cover,
   only `SitesFaithful`, `CellsAccumulate`, `CellsLawful` and that a listed
   operation cell holds a value at the site.
2. **Reordering.** An execution of the taken choice whose trace is covered
   and has no race is reordered into a serial one by exchanging adjacent
   steps of different strands, at least one a member of a taken site, that
   do not depend on each other: no conflicting accesses
   (`PermissionSeparates`, race freedom), neither started or joined by the
   other, and their ordered effects exchanged in the inputs
   (`MemberReordering`). The exchange is one lemma on the machine, proved
   from the frame lemmas: two such steps taken in one order can be taken in
   the other, to machines that hold the same state (`Machine.Same`). Part
   L1's `StepsCommute` is the same lemma for two steps both allowed at one
   machine, so the frame lemmas serve both parts.

The ends of two handles of one object by two strands do not exchange as
steps: the strand that ends the last one owes the end of life. Part L1 met
this (`research/investigations/l1-determinism/README.md`, question 5). The
serial half therefore compares machines up to which strand owes an end of
life, or the reordering keeps the relative order of handle ends of one
object and `MemberReordering` does not exchange them; block A decides which
on the fixtures.

Before a proof of either half is written, block A states each lemma the
halves exchange as a closed `Prop` and tests it over every interleaving of
the fixture scripts, as item 503 did for the local properties of
determinism: a false lemma fails a `#guard` before anyone proves from it.

## 7. How the work divides

Block A is this work. The blocks after it take block A's statements as
premises, as items 798 to 803 take item 511's.

| Block | Does | Starts |
| --- | --- | --- |
| A | corrects the statements of section 1 and 2, each with its instance first; restates and re-proves the two recombination theorems over a carrier and proves `AccumulationAnyTree`; states the frame lemmas, the invariants, the exchange lemma and the two halves of section 6 as open statements, each tested on the fixtures; updates `LEAN-L12.md`'s hand-off table | now |
| S | proves `CertificateGivesDisjointness` and `NoLinearSelfHandle`, neither of which reads the step function | now, beside A |
| F1, F2, F3 | prove the frame lemmas of the step function: rows, calls and returns; objects, releases and atomic statements; sites, starts and joins | after A and part L6's model |
| I | proves this part's invariants: members and their starters, references, what a statement holds; the identities are `ReachableWellFormed`, which item 777 proves and this block takes as a premise | after A and part L6's model |
| G1 | proves `GuardHoldsAtEffect` and `GuardChangesOnlyByWrites` from F | after A and part L6's model |
| G2 | proves `ReadOnlyNeverWrites`, `FrozenNeverChanges` and `AtomicExclusive` from F and I | after A and part L6's model |
| R1 | proves `StartedStrandIsolated` and `PermissionSeparates` from F and I | after A and part L6's model |
| R2 | proves `ChapterTwelveRaceFree` from R1, G2 and I | after A and part L6's model |
| X | proves the exchange lemma from F and I | after A and part L6's model |
| M1 | proves the serial half | after A and part L6's model |
| M2 | proves the reordering half and the three simulation statements from X, M1, R1 and R2 | after A and part L6's model |
| Z | fills the table: each statement's theorem from the theorems above, once the statements of part L1 they rest on are proved | last |

**Part L6's model.** Item 494 (part L6, calls and effects) has not merged on
2026-12-07: `theorems.txt` has no row of part L6. It changes the step
function (`LEAN-L12.md`, "The interface the other parts meet"; item 777's
background names host steps and host events), which is why items 777 to 779
of part L1 wait for it. A proof that splits the step function by cases would
be redone by that change, so every block but A and S waits for it as well.
That item 494 changes the step function is read from those two texts, not
from its branch; block A confirms it before the blocks open.

**So that the change leaves A's statements standing**, A states a frame
lemma over a step's footprint and not per control: what a step changes lies
under the places of its write accesses, the bindings of an activation it
begins or ends, and the roots of an object it creates or whose life it ends;
and a step is defined, with the same events, at every machine that agrees
with this one on the places its accesses name and on what it reads of its
strand and its objects. F1 to F3 prove them by cases over the controls.

**Shared with part L1.** Items 777, 778 and 779 have not started (no run on
2026-12-07) and each splits the step function by cases. The frame lemmas are
the ones `StepsCommute` (item 779) needs, and `StepsCommute` follows from the
exchange lemma of block X once `SafeRuns` gives that the two steps do not
conflict. A states the exchange lemma so that it does: two steps of different
strands, whose footprints are independent, both allowed at one machine, can
be taken in either order to machines that hold the same state; and the second
of two such steps taken one after the other is allowed before the first. The
items of part L1 then take these statements as premises instead of proving
their own.

## 8. The table

`theorems.txt` admits `proved THEOREM`, the theorem's type being exactly the
statement, or `open`. A block proves `X_of (h₁ : S₁) … : X` from the
statements it rests on and leaves `X` open, as `inputsDetermineContexts_of`
does; block Z writes `theorem x : X := x_of s₁ …` when the premises are
proved. No row is filled by a conditional proof, so a cycle of conditional
proofs fills nothing, and the table's format does not change. The rows of
part L12 are therefore filled only after part L1's `ReachableWellFormed` is
proved, which is item 777's. Item 514's own completion condition, every row
of part L12 filled, is block Z's.
