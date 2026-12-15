import Whitefoot.FirstCase
import Whitefoot.WalkSafe
import Whitefoot.RaceByEvents
import Whitefoot.WaitingChild

/-!
# The walk of every interleaving of the first concurrent case

The kernel follows every interleaving of `firstCaseCode` from its start under
the empty environment with every order open (`walk`, `Walk.lean`), by
`decide +kernel` (`firstCase_walk`), once for the first case's safety, its
progress and what a step of the root context keeps of the context it
started.

- At each machine it tests that no strand's next step reads the environment
  and no strand is stuck (`checked`, `WalkSafe.lean`), and that where the
  started context waits at its atomic statement the root context's step
  leaves that context's bindings out of its footprint and, where it writes
  the shared state, makes the guard true from false (`childKeptAt`,
  `WaitingChild.lean`); `firstCaseNode` is the two.
- Along each sequence of steps it carries how far the shared object's state
  has got (`firstCasePhase`): 1 once it has held 1, then 2 once it has held 2
  after that.
- At each machine where no strand has a step (`firstCaseEndsWell`) it tests
  that the execution ended with status 0; that its trace ends each handle of
  the shared object before the object's end of life and that before the end
  (`lifeEndsBeforeEnd`); that its trace has no race by the check by events
  (`racesE`, `RaceByEvents.lean`); that its trace holds the events of
  `firstCaseOrder` in order; and that the state held 1 and then 2.
- No sequence of steps takes `firstCaseWalkSteps` steps.

`FirstCaseSafety.lean` carries the walk to every environment with
`walk_safe` and turns it into the first case's safety statements;
`FirstCaseProgress.lean` carries it with `walk_unordered_envFree`
(`firstCase_walk_every`) and turns it into the progress;
`WaitingChildKept.lean` turns it into `FirstCaseWaitingChildKept`. Each proof reads the
test where no strand has a step only through a lemma that projects its own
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

/-- The test where no strand has a step: the execution ended with status 0,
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
theorem firstCaseNode_parts : ∀ x, firstCaseNode x = true →
    envFree firstCaseCode x = true ∧ noneStuck firstCaseCode ({} : Env).unordered x = true := by
  intro x hx
  simp only [firstCaseNode, Bool.and_eq_true] at hx
  exact checked_parts x hx.1

/-- What the test at each machine gives `WaitingChildKept`. -/
theorem firstCaseNode_kept : ∀ x, firstCaseNode x = true →
    envFree firstCaseCode x = true ∧ childKeptAt firstCaseCode x = true := by
  intro x hx
  simp only [firstCaseNode, Bool.and_eq_true] at hx
  exact ⟨(checked_parts x hx.1).1, hx.2⟩

/-- The number of steps the walk is given. The longest execution takes 28
(`research/investigations/places-and-progress/FIRST-CASE.md`). -/
def firstCaseWalkSteps : Nat := 40

/-- What the test where no strand has a step gives the safety. -/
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

/-- What the test where no strand has a step gives the progress. -/
theorem firstCaseEndsWell_progress {p : Nat} {m : Machine SourcePt}
    (h : firstCaseEndsWell p m = true) :
    m.ended = some (.owned (exitStatusValue 0)) ∧
      eventsInOrder m.trace.toList firstCaseOrder = true ∧ p = 2 := by
  simp only [firstCaseEndsWell, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.2, h.2⟩

/-- Every interleaving of the first case, under the empty environment with
every order open, passes `firstCaseNode` at each machine and
`firstCaseEndsWell` with its phase where no strand has a step, and none takes
`firstCaseWalkSteps` steps. -/
theorem firstCase_walk :
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  decide +kernel

/-- The walk is true under every environment with every order open. -/
theorem firstCase_walk_every (env : Env) :
    walk firstCaseCode env.unordered firstCaseNode firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  rw [walk_unordered_envFree (c := firstCaseCode) (node := firstCaseNode)
    (env₂ := ({} : Env)) fun x hx => (firstCaseNode_parts x hx).1]
  exact firstCase_walk

end Kernel
