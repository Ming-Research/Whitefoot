import Whitefoot.FirstCaseBodies
import Whitefoot.WalkSafe
import Whitefoot.WalkSplit
import Whitefoot.RaceByEvents
import Whitefoot.WaitingChild

/-!
# What the walk of the first concurrent case tests

The tests of `firstCase_walk` (`FirstCaseWalk.lean`), what each gives the
proofs that use the walk, and the slices the kernel checks it in. The walk is
split at depth `firstCaseSplit` (`WalkSplit.lean`): `firstCaseFrontier` lists
the paths of the machines at that depth, and each `firstCaseSlice` is the walk
from `firstCaseSliceLength` of them. The files `FirstCaseWalkPart1.lean` and
on check the slices and import none of each other, so the build checks them
side by side, and one process holds few of them.
-/

namespace Kernel

/-- The shared object of the first case: the first object the root context
makes. -/
def firstCaseObject : ObjId := ([], 0)

/-- The `u64` the first case's shared object's state holds, if it holds one. -/
def firstCaseStateValue (m : Machine SourcePt) : Option Int :=
  match m.store.get? ⟨.state firstCaseObject, []⟩ with
  | some (.owned (.int 64 false k)) => some k
  | _ => none

/-- How far the shared state has got: 1 once it has held 1, then 2 once it
has held 2 after that. -/
def firstCasePhase (p : Nat) (m : Machine SourcePt) : Nat :=
  if p = 0 ∧ firstCaseStateValue m = some 1 then 1
  else if p = 1 ∧ firstCaseStateValue m = some 2 then 2
  else p

/-- The test where no source has a step: the execution ended with status 0,
each object's end of life comes after the ends of its handles and before the
end, the trace has no race, its events of `firstCaseOrder` come in order, and
the shared state held 1 and later 2. -/
def firstCaseEndsWell (p : Nat) (m : Machine SourcePt) : Bool :=
  decide (m.ended = some (.owned (exitStatusValue 0))) && lifeEndsBeforeEnd m.trace.toList &&
    !racesE m.trace.toList && eventsInOrder m.trace.toList firstCaseOrder && decide (p = 2)

/-- Whether a machine records its trace, the step of every running frame
realizes its node of `firstCaseBodies`, and every object a strand's atomic
statement holds or has begun on lives. -/
def firstCaseRealized (m : Machine SourcePt) : Bool :=
  m.record && realizedAt firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts firstCaseNodeOf
    firstCaseValues firstCaseIns m && statementObjectsLiveB m

/-- The test at each machine: `checked`, that a step of the root context
keeps the started context that waits at its guard (`childKeptAt`), and that
the machine realizes the program (`firstCaseRealized`). -/
def firstCaseNode (m : Machine SourcePt) : Bool :=
  checked firstCaseCode m && childKeptAt firstCaseCode m && firstCaseRealized m

/-- What the test at each machine gives `walk_safe`. -/
theorem firstCaseNode_parts : ∀ x, firstCaseNode x = true → checked firstCaseCode x = true := by
  intro x hx
  simp only [firstCaseNode, Bool.and_eq_true] at hx
  exact hx.1.1

/-- What the test at each machine gives `WaitingChildKept`. -/
theorem firstCaseNode_kept : ∀ x, firstCaseNode x = true →
    envFree firstCaseCode x = true ∧ childKeptAt firstCaseCode x = true := by
  intro x hx
  simp only [firstCaseNode, Bool.and_eq_true] at hx
  exact ⟨(checked_parts x hx.1.1).1, hx.1.2⟩

/-- What the test at each machine gives `realizes_of_walk`. -/
theorem firstCaseNode_realized : ∀ x, firstCaseNode x = true →
    envFree firstCaseCode x = true ∧ x.record = true ∧
      realizedAt firstCaseCode firstCaseCells firstCaseBodies firstCaseNoFacts firstCaseNodeOf firstCaseValues
        firstCaseIns x = true := by
  intro x hx
  simp only [firstCaseNode, firstCaseRealized, Bool.and_eq_true] at hx
  exact ⟨(checked_parts x hx.1.1).1, hx.2.1.1, hx.2.1.2⟩

/-- What the test at each machine says of the objects atomic statements hold
or have begun on. -/
theorem firstCaseNode_live : ∀ x, firstCaseNode x = true → statementObjectsLiveB x = true := by
  intro x hx
  simp only [firstCaseNode, firstCaseRealized, Bool.and_eq_true] at hx
  exact hx.2.2

/-- The number of steps the walk is given. The longest execution takes 36
(`research/investigations/places-and-progress/FIRST-CASE.md`). -/
def firstCaseWalkSteps : Nat := 40

/-- What the test where no source has a step gives the safety. -/
theorem firstCaseEndsWell_safety {p : Nat} {m : Machine SourcePt}
    (h : firstCaseEndsWell p m = true) :
    m.ended = some (.owned (exitStatusValue 0)) ∧ lifeEndsBeforeEnd m.trace.toList = true ∧
      racesE m.trace.toList = false := by
  simp only [firstCaseEndsWell, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, ?_⟩
  have hr := h.1.1.2
  cases hn : racesE m.trace.toList with
  | false => rfl
  | true =>
    rw [hn] at hr
    simp at hr

/-- What the test where no source has a step gives the progress. -/
theorem firstCaseEndsWell_progress {p : Nat} {m : Machine SourcePt}
    (h : firstCaseEndsWell p m = true) :
    m.ended = some (.owned (exitStatusValue 0)) ∧
      eventsInOrder m.trace.toList firstCaseOrder = true ∧ p = 2 := by
  simp only [firstCaseEndsWell, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.2, h.2⟩

/-! ## The slices -/

/-- The depth the walk is split at. -/
def firstCaseSplit : Nat := 18

/-- The paths of the machines at depth `firstCaseSplit`. The check of the
walk's top asks that every path it meets be here. -/
def firstCaseFrontier : List (List Nat) :=
  lit% pathsAt firstCaseCode ({} : Env).unordered 18 (Machine.start firstCaseCode)

/-- How many paths of the frontier a slice walks from. -/
def firstCaseSliceLength : Nat := 16

/-- The walk of the steps left from the machines of the `k`-th slice of the
frontier. -/
def firstCaseSlice (k : Nat) : Bool :=
  walkSlice firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase firstCaseEndsWell
    (firstCaseWalkSteps - firstCaseSplit) 0 (Machine.start firstCaseCode) firstCaseFrontier
    (k * firstCaseSliceLength) firstCaseSliceLength

end Kernel
