import Whitefoot.FirstCase
import Whitefoot.Walk

/-!
# The walk of every interleaving of the first case

The kernel evaluates one walk (`Walk.lean`) of `firstCaseCode` from its
start under the first case's environment with every order open, by
`decide +kernel` (`firstCase_walk`). Its test at each machine is that no
strand's next step reads the environment (`envFree`), so the walk is true
under every environment with every order open (`firstCase_walk_every`);
along each sequence of steps it carries how far the shared object's state
has got (`firstCasePhase`): 1 once it has held 1, then 2 once it has held 2
after that; and its test where no strand has a step (`firstCaseEndsWell`) is
that the execution ended with status 0, its trace holding the events of
`firstCaseOrder` in order, after the state held 1 and then 2. No sequence of
steps takes `firstCaseWalkSteps` steps.

The first case's progress (`FirstCaseProgress.lean`) and its safety read
this one walk. The test at each machine grows by the safety's test that no
strand is stuck, and the test where no strand has a step by the safety's
tests of the trace, while the exit status is tested once, so the kernel
walks the interleavings once for both. Each proof reads the test where no
strand has a step only through a lemma that projects its own conjuncts
(`firstCaseEndsWell_progress` for the progress), and the test at each
machine only where it turns the walk into every environment, so a test added
for the other leaves it unchanged.

Nothing here formalizes a sentence of the specification: it is the kernel's
evaluation that part L14's proofs of the first case read.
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
its trace holds the events of `firstCaseOrder` in order, and its shared state
held 1 and later 2. -/
def firstCaseEndsWell (p : Nat) (m : Machine SourcePt) : Bool :=
  decide (m.ended = some (.owned (exitStatusValue 0))) &&
    eventsInOrder m.trace.toList firstCaseOrder && decide (p = 2)

/-- The number of steps the walk is given. The longest execution takes 28
(`research/investigations/places-and-progress/FIRST-CASE.md`). -/
def firstCaseWalkSteps : Nat := 40

/-- What the test where no strand has a step gives the progress. -/
theorem firstCaseEndsWell_progress {p : Nat} {m : Machine SourcePt}
    (h : firstCaseEndsWell p m = true) :
    m.ended = some (.owned (exitStatusValue 0)) ∧
      eventsInOrder m.trace.toList firstCaseOrder = true ∧ p = 2 := by
  simp only [firstCaseEndsWell, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Every interleaving of the first case under its environment with every
order open, evaluated by the kernel. -/
theorem firstCase_walk :
    walk firstCaseCode firstCaseEnv.unordered (envFree firstCaseCode) firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  decide +kernel

/-- The walk is true under every environment with every order open. -/
theorem firstCase_walk_every (env : Env) :
    walk firstCaseCode env.unordered (envFree firstCaseCode) firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  rw [walk_unordered_envFree (c := firstCaseCode) (node := envFree firstCaseCode)
    (env₂ := firstCaseEnv) fun _ h => h]
  exact firstCase_walk

end Kernel
