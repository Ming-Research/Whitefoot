import Whitefoot.FirstCase
import Whitefoot.WalkSafe
import Whitefoot.RaceByEvents
import Whitefoot.WaitingChild

/-!
# The walk of every interleaving of the first concurrent case

The kernel follows every interleaving of `firstCaseCode` from its start under
the empty environment with every order open (`walk`, `Walk.lean`). The proof
keeps the phase and machine of each path at depth 13, checks the remaining
walks in four sequential kernel reductions and joins the groups in
`firstCase_walk`. Safety, progress and the root context's preservation of
the started context all use that theorem.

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

section

set_option Elab.async false

/-- The walks left after `d` steps. A failed node or terminal test leaves
an obligation that no group can discharge. -/
private def firstCasePendingAt : Nat → Nat → Machine SourcePt → List (Option (Nat × Machine SourcePt))
  | 0, p, m => [some (p, m)]
  | d + 1, p, m =>
    if firstCaseNode m then
      let ms := nextMachines firstCaseCode ({} : Env).unordered m
      if ms.isEmpty then (if firstCaseEndsWell p m then [] else [none])
      else ms.flatMap fun m' => firstCasePendingAt d (firstCasePhase p m') m'
    else [none]

private def finishPart : Option (Nat × Machine SourcePt) → Bool
  | none => false
  | some (p, m) =>
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
      firstCaseEndsWell (firstCaseWalkSteps - 13) p m

private theorem walkFromParts (d p : Nat) (m : Machine SourcePt)
    (ok : ∀ x ∈ firstCasePendingAt d p m, finishPart x = true) :
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
      firstCaseEndsWell ((firstCaseWalkSteps - 13) + d) p m = true := by
  induction d generalizing p m with
  | zero => exact ok (some (p, m)) (by simp [firstCasePendingAt])
  | succ d ih =>
    rw [Nat.add_succ, walk_succ, Bool.and_eq_true]
    have hn : firstCaseNode m = true := by
      by_cases hn : firstCaseNode m = true
      · exact hn
      · have bad : false = true := ok none (by simp [firstCasePendingAt, hn])
        cases bad
    refine ⟨hn, ?_⟩
    by_cases h : (nextMachines firstCaseCode ({} : Env).unordered m).isEmpty = true
    · rw [ite_eq_left h]
      by_cases hl : firstCaseEndsWell p m = true
      · exact hl
      · have bad : false = true := ok none (by simp [firstCasePendingAt, hn, h, hl])
        cases bad
    · rw [ite_eq_right h, List.all_eq_true]
      intro m' hm
      apply ih
      intro x hx
      apply ok
      simp only [firstCasePendingAt, ite_eq_left hn, ite_eq_right h]
      exact List.mem_flatMap.mpr ⟨m', hm, hx⟩

private def eachGroup {α : Type} (f : α → Bool) (xs : List α) (n k : Nat) : Bool :=
  (xs.zipIdx n).all fun z => if z.2 % 4 != k then true else f z.1

private theorem combineGroups {α : Type} (f : α → Bool) (xs : List α) (n : Nat)
    (h : ∀ k : Nat, k < 4 → eachGroup f xs n k = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    simp only [eachGroup, List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | ht
    · simpa using (h (n % 4) (Nat.mod_lt _ (by decide))).1
    · exact ih (n + 1) (fun k hk => (h k hk).2) b ht

private def checkGroup (k : Nat) : Bool :=
  eachGroup finishPart (firstCasePendingAt 13 0 (Machine.start firstCaseCode)) 0 k

private theorem g0 : checkGroup 0 = true := by decide +kernel
private theorem g1 : checkGroup 1 = true := by decide +kernel
private theorem g2 : checkGroup 2 = true := by decide +kernel
private theorem g3 : checkGroup 3 = true := by decide +kernel

private theorem allGroups (k : Nat) (hk : k < 4) : checkGroup k = true := by
  have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact g0
  · exact g1
  · exact g2
  · exact g3

/-- Every interleaving of the first case, under the empty environment with
every order open, passes `firstCaseNode` at each machine and
`firstCaseEndsWell` with its phase where no source has a step, and none takes
`firstCaseWalkSteps` steps. -/
theorem firstCase_walk :
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  exact walkFromParts 13 0 (Machine.start firstCaseCode)
    (combineGroups finishPart (firstCasePendingAt 13 0 (Machine.start firstCaseCode)) 0 allGroups)

end

end Kernel
