import Whitefoot.FirstCase
import Whitefoot.WalkSafe
import Whitefoot.WalkSplit
import Whitefoot.RaceByEvents
import Whitefoot.WaitingChild

/-!
# The walk of every interleaving of the first concurrent case

The kernel follows every interleaving of `firstCaseCode` from its start under
the empty environment with every order open (`walk`, `Walk.lean`), by
`decide +kernel` (`firstCase_walk`), once for the first case's safety, its
progress and what a step of the root context keeps of the context it
started.

- The walk follows the steps of every source: each strand's and the host's.
  Under the empty environment no host outcome is given and the host never
  terminates the execution, so the host takes no step there; every other
  environment adds at most the host's termination as a last step
  (`reaches_empty`, `path_empty`).
- At each machine it tests that no strand's next step reads the environment,
  none is stuck and none takes more than one host effect, and that the host
  has not ended the execution (`checked`, `WalkSafe.lean`), and that where the
  started context waits at its atomic statement the root context's step
  leaves that context's bindings out of its footprint and, where it writes
  the shared state, makes the guard true from false (`childKeptAt`,
  `WaitingChild.lean`); `firstCaseNode` is the two.
- Along each sequence of steps it carries how far the shared object's state
  has got (`firstCasePhase`): 1 once it has held 1, then 2 once it has held 2
  after that.
- At each machine where no source has a step (`firstCaseEndsWell`) it tests
  that the execution ended with status 0; that its trace ends each handle of
  the shared object before the object's end of life and that before the end
  (`lifeEndsBeforeEnd`); that its trace has no race by the check by events
  (`racesE`, `RaceByEvents.lean`); that its trace holds the events of
  `firstCaseOrder` in order; and that the state held 1 and then 2.
- No sequence of steps takes `firstCaseWalkSteps` steps.

`FirstCaseSafety.lean` carries the walk to every environment with
`walk_safe` and turns it into the first case's safety statements;
`FirstCaseProgress.lean` carries it with `path_empty` and turns it into the
progress;
`WaitingChildKept.lean` turns it into `FirstCaseWaitingChildKept`. Each proof reads the
test where no source has a step only through a lemma that projects its own
conjuncts (`firstCaseEndsWell_safety`, `firstCaseEndsWell_progress`), so a
test added for one leaves the other's proof unchanged.

The walk alone is in this file, since it is the costliest step of the
proofs; what it costs is in
`research/investigations/places-and-progress/FIRST-CASE.md`.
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

/-- The test at each machine: `checked`, and that a step of the root context
keeps the started context that waits at its guard (`childKeptAt`). -/
def firstCaseNode (m : Machine SourcePt) : Bool :=
  checked firstCaseCode m && childKeptAt firstCaseCode m

/-- What the test at each machine gives `walk_safe`. -/
theorem firstCaseNode_parts : ∀ x, firstCaseNode x = true → checked firstCaseCode x = true := by
  intro x hx
  simp only [firstCaseNode, Bool.and_eq_true] at hx
  exact hx.1

/-- What the test at each machine gives `WaitingChildKept`. -/
theorem firstCaseNode_kept : ∀ x, firstCaseNode x = true →
    envFree firstCaseCode x = true ∧ childKeptAt firstCaseCode x = true := by
  intro x hx
  simp only [firstCaseNode, Bool.and_eq_true] at hx
  exact ⟨(checked_parts x hx.1).1, hx.2⟩

/-- The number of steps the walk is given. The longest execution takes 28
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

-- The root starts the child on its fifth step. At depth nine the child
-- can already be waiting or the root can already have set the cell.
-- Carry the actual phase of each path across the cut. Check the branches
-- in sequence so the kernel can release each before starting the next.
set_option Elab.async false

private def firstCasePaths : List (List Nat) :=
  pathsAt firstCaseCode ({} : Env).unordered 9 (Machine.start firstCaseCode)

private def firstCaseBranch : List Nat → Bool :=
  walkAtWith firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
    firstCaseEndsWell (firstCaseWalkSteps - 9) 0 (Machine.start firstCaseCode)

private theorem branch0 : (firstCasePaths.take 1).all firstCaseBranch = true := by
  decide +kernel

private theorem branch1 : ((firstCasePaths.drop 1).take 1).all firstCaseBranch = true := by
  decide +kernel

private theorem branch2 : ((firstCasePaths.drop 2).take 1).all firstCaseBranch = true := by
  decide +kernel

private theorem branch3 : ((firstCasePaths.drop 3).take 1).all firstCaseBranch = true := by
  decide +kernel

private theorem remainingBranches : (firstCasePaths.drop 4).all firstCaseBranch = true := by
  decide +kernel

private theorem branchesFrom (i : Nat)
    (next : ((firstCasePaths.drop i).take 1).all firstCaseBranch = true)
    (rest : (firstCasePaths.drop (i + 1)).all firstCaseBranch = true) :
    (firstCasePaths.drop i).all firstCaseBranch = true := by
  rw [← List.take_append_drop 1 (firstCasePaths.drop i), List.all_append, List.drop_drop]
  exact Bool.and_eq_true_iff.mpr ⟨next, rest⟩

/-- Every interleaving of the first case, under the empty environment with
every order open, passes `firstCaseNode` at each machine and
`firstCaseEndsWell` with its phase where no source has a step, and none takes
`firstCaseWalkSteps` steps. -/
theorem firstCase_walk :
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  refine walk_of_split_at_with (done := firstCasePaths) (d := 9) (n := firstCaseWalkSteps - 9) ?_ ?_
  · decide +kernel
  · change ∀ p ∈ firstCasePaths, firstCaseBranch p = true
    rw [← List.all_eq_true]
    exact branchesFrom 0 branch0 (branchesFrom 1 branch1 (branchesFrom 2 branch2
      (branchesFrom 3 branch3 remainingBranches)))

end Kernel
