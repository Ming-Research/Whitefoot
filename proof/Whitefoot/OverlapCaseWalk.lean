module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public meta import Whitefoot.OverlapCase
public meta import Whitefoot.SourceSites
public meta import Whitefoot.WalkSplit
public import Whitefoot.OverlapCase
public import Whitefoot.WalkChoice
public import Whitefoot.WalkSplit
public import Whitefoot.WalkTests
public import Whitefoot.RaceByEvents

/-!
# The walks of every interleaving of the first case of automatic overlap

The kernel follows every interleaving of the case's code
(`OverlapCase.lean`) from its start, by `decide +kernel`, under the choice
that overlaps nothing (`overlapCase_walk_inOrder`) and under the one that
takes its site (`overlapCase_walk_taken`), and every interleaving of its
source executed in order (`overlapCase_walk_plain`). `walk_safe_choice`
carries the first two to every environment, since every environment chooses
one of the two at the case's one site; `walk_safe` carries the third. The
walks' environments name no termination, so the host never ends an execution
they follow; `reaches_lift` and `notTerminates_of_end` (`WalkTests.lean`)
carry an execution the host does not end to every environment that does not
terminate before the end, which an execution that ends shows.
`OverlapCaseResults.lean` turns the walks into the case's statements.

- At each machine of the code with its site (`overlapCaseNode`) the walk
  tests that no strand reads an input or is stuck and that every strand that
  reads the choice reads it at the site's key (`checkedAt`), and that the
  machine's end and external history are those of a machine the source in
  order reaches: nothing before the end, the in-order end's after it
  (`overlapCaseHistoryAlike`); that no strand's next step takes a host effect
  unless it ends the execution, and that one takes it (`hostAtEnd`); and that
  the host has not ended the execution.
- At each machine of it where no strand has a step (`overlapCaseLeaf`) it
  tests that the execution ended with status 0, that its trace has no race by
  the check by events (`racesE`), that its store, end and external history
  are those of the machine the source in order ends at (`endsAlike`), and
  that every taken member has completed (`membersCompleteTest`).
- At each machine of the source in order (`overlapCasePlainNode`) it tests
  `checked`, `hostAtEnd`, and that `left` and `right` do not hold 0 and 5
  (`rightBeforeLeftTest`); where no strand has a step
  (`overlapCasePlainLeaf`), that the execution ended with status 0 alike the
  in-order end.
- No sequence of steps takes `overlapCaseWalkSteps` steps.

The machine the source in order ends at, `overlapCaseInOrderEnd`, is the end
of one run of its code; the walk of the source in order shows that every
execution of it ends alike that one. The kernel also finds, under the choice
that takes the site, a machine that holds 5 in `right` while `left` still
holds 0 (`overlapCase_reaches_rightBeforeLeft`).
-/

@[expose] public section


namespace Kernel

/-- The machine one run of the case's source executed in order ends at. -/
def overlapCaseInOrderEnd : Option (Machine SourcePt) :=
  match runFrom overlapCasePlainCode ({} : Env) 40 (Machine.start overlapCasePlainCode) with
  | .ended _ m => some m
  | _ => none

/-- Whether a machine's end and external history are those of a machine the
source in order reaches: where it has not ended, no host event; where it has,
the in-order end's end and history. -/
def overlapCaseHistoryAlike (m : Machine SourcePt) : Bool :=
  match overlapCaseInOrderEnd, m.ended with
  | some r, some v =>
    decide (some v = r.ended) &&
      decide ((history m.trace).map Event.proj = (history r.trace).map Event.proj)
  | some _, none => (history m.trace).isEmpty
  | none, _ => false

/-- Whether a machine holds 5 in `right` while `left` still holds 0
(`RightBeforeLeft`). -/
def rightBeforeLeftTest (m : Machine SourcePt) : Bool :=
  decide (m.store.get? overlapCaseLeft = some (.owned (.int 64 false 0)) ∧
    m.store.get? overlapCaseRight = some (.owned (.int 64 false 5)))

/-- The test at each machine of the case's code under the choice `e`. -/
def overlapCaseNode (e : Env) (m : Machine SourcePt) : Bool :=
  checkedAt overlapCaseCode e ([], 0) m && overlapCaseHistoryAlike m &&
    hostAtEnd overlapCaseCode e.unordered m && !m.endedByHost

/-- The test where no strand of the case's code has a step. -/
def overlapCaseLeaf (_ : Unit) (m : Machine SourcePt) : Bool :=
  decide (m.ended = some [(.owned (exitStatusValue 0))]) && !racesE m.trace.toList &&
    endsAlike overlapCaseInOrderEnd m && membersCompleteTest m

/-- The test at each machine of the source executed in order. -/
def overlapCasePlainNode (m : Machine SourcePt) : Bool :=
  checked overlapCasePlainCode m && !rightBeforeLeftTest m &&
    hostAtEnd overlapCasePlainCode ({} : Env).unordered m

/-- The test where no strand of the source executed in order has a step. -/
def overlapCasePlainLeaf (_ : Unit) (m : Machine SourcePt) : Bool :=
  decide (m.ended = some [(.owned (exitStatusValue 0))]) && endsAlike overlapCaseInOrderEnd m

/-- The walks include each member's call row and its return from the
member frame. Each walk checks that its fuel covers every execution. -/
def overlapCaseWalkSteps : Nat := 20

theorem rightBeforeLeft_of_test {m : Machine SourcePt} (h : rightBeforeLeftTest m = true) :
    RightBeforeLeft m := by
  unfold rightBeforeLeftTest at h
  have hp := of_decide_eq_true h
  exact hp

theorem not_rightBeforeLeft_of_test {m : Machine SourcePt} (h : rightBeforeLeftTest m = false) :
    ¬ RightBeforeLeft m := by
  unfold rightBeforeLeftTest at h
  have hp := of_decide_eq_false h
  exact hp

/-- What the test at each machine of the case's code gives `walk_safe_choice`. -/
theorem overlapCaseNode_parts {e : Env} : ∀ x, overlapCaseNode e x = true →
    inputFree overlapCaseCode x = true ∧ noneStuck overlapCaseCode e.unordered x = true ∧
      oneHost overlapCaseCode e.unordered x = true ∧ choiceAt overlapCaseCode ([], 0) x = true := by
  intro x hx
  simp only [overlapCaseNode, Bool.and_eq_true] at hx
  exact checkedAt_parts x hx.1.1.1

/-- What the test at each machine of the case's code says of its history. -/
theorem overlapCaseNode_history {e : Env} {m : Machine SourcePt} (h : overlapCaseNode e m = true) :
    overlapCaseHistoryAlike m = true := by
  simp only [overlapCaseNode, Bool.and_eq_true] at h
  exact h.1.1.2

/-- What the test at each machine of the case's code says of its host
effects. -/
theorem overlapCaseNode_host {e : Env} {m : Machine SourcePt} (h : overlapCaseNode e m = true) :
    hostAtEnd overlapCaseCode e.unordered m = true := by
  simp only [overlapCaseNode, Bool.and_eq_true] at h
  exact h.1.2

/-- The test at each machine of the case's code says that the host has not
ended the execution. -/
theorem overlapCaseNode_byHost {e : Env} {m : Machine SourcePt} (h : overlapCaseNode e m = true) :
    m.endedByHost = false := by
  simp only [overlapCaseNode, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- What `overlapCaseHistoryAlike` says of a machine that has not ended: it
has no host event. -/
theorem overlapCaseHistoryAlike_none {m : Machine SourcePt} (h : overlapCaseHistoryAlike m = true)
    (he : m.ended = none) : history m.trace = [] := by
  unfold overlapCaseHistoryAlike at h
  rw [he] at h
  cases hr : overlapCaseInOrderEnd with
  | none =>
    rw [hr] at h
    simp at h
  | some r =>
    rw [hr] at h
    cases hl : history m.trace with
    | nil => rfl
    | cons e es =>
      rw [hl] at h
      simp at h

/-- What the test where no strand of the case's code has a step gives. -/
theorem overlapCaseLeaf_parts {a : Unit} {m : Machine SourcePt} (h : overlapCaseLeaf a m = true) :
    m.ended = some [(.owned (exitStatusValue 0))] ∧ racesE m.trace.toList = false ∧
      endsAlike overlapCaseInOrderEnd m = true ∧ membersCompleteTest m = true := by
  simp only [overlapCaseLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, ?_, h.1.2, h.2⟩
  have hr := h.1.1.2
  cases hn : racesE m.trace.toList with
  | false => rfl
  | true =>
    rw [hn] at hr
    simp at hr

/-- What the test at each machine of the source in order gives `walk_safe`. -/
theorem overlapCasePlainNode_parts : ∀ x, overlapCasePlainNode x = true →
    checked overlapCasePlainCode x = true := by
  intro x hx
  simp only [overlapCasePlainNode, Bool.and_eq_true] at hx
  exact hx.1.1

/-- What the test at each machine of the source in order says of its host
effects. -/
theorem overlapCasePlainNode_host {m : Machine SourcePt} (h : overlapCasePlainNode m = true) :
    hostAtEnd overlapCasePlainCode ({} : Env).unordered m = true := by
  simp only [overlapCasePlainNode, Bool.and_eq_true] at h
  exact h.2

/-- What the test at each machine of the source in order says of `left` and
`right`. -/
theorem overlapCasePlainNode_not_rightBeforeLeft {m : Machine SourcePt}
    (h : overlapCasePlainNode m = true) : ¬ RightBeforeLeft m := by
  simp only [overlapCasePlainNode, Bool.and_eq_true] at h
  have hn := h.1.2
  apply not_rightBeforeLeft_of_test
  cases hb : rightBeforeLeftTest m with
  | false => rfl
  | true =>
    rw [hb] at hn
    simp at hn

/-- What the test where no strand of the source in order has a step gives. -/
theorem overlapCasePlainLeaf_parts {a : Unit} {m : Machine SourcePt} (h : overlapCasePlainLeaf a m = true) :
    m.ended = some [(.owned (exitStatusValue 0))] ∧ endsAlike overlapCaseInOrderEnd m = true := by
  simp only [overlapCasePlainLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Every interleaving of the case's code under the choice that overlaps
nothing, with every order open, passes `overlapCaseNode` at each machine and
`overlapCaseLeaf` where no strand has a step, within `overlapCaseWalkSteps`
steps. -/
theorem overlapCase_walk_inOrder :
    walk overlapCaseCode ({} : Env).unordered (overlapCaseNode {}) (fun _ _ => ()) overlapCaseLeaf
      overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true := by
  decide +kernel

-- The choice that takes the site has the most machines, so the kernel checks
-- its walk in parts, one after another.
set_option Elab.async false

/-- The depth the walks of the choice that takes the site are split at. -/
def overlapCaseSplit : Nat := 8

/-- The paths of the machines at that depth. The check of a walk's top computes
them again. -/
def overlapCaseFrontier : List (List Nat) :=
  lit% pathsAt overlapCaseCode overlapTaken.unordered 8 (Machine.start overlapCaseCode)

def takenPart : Nat → Bool :=
  walkPart overlapCaseCode overlapTaken.unordered (overlapCaseNode overlapTaken) (fun _ _ => ())
    overlapCaseLeaf (overlapCaseWalkSteps - overlapCaseSplit) () (Machine.start overlapCaseCode)
    overlapCaseFrontier 4

private theorem taken0 : takenPart 0 = true := by decide +kernel
private theorem taken1 : takenPart 1 = true := by decide +kernel
private theorem taken2 : takenPart 2 = true := by decide +kernel
private theorem taken3 : takenPart 3 = true := by decide +kernel

/-- Every interleaving of the case's code under the choice that takes its
site, with every order open, passes the same tests within the same number of
steps. -/
theorem overlapCase_walk_taken :
    walk overlapCaseCode overlapTaken.unordered (overlapCaseNode overlapTaken) (fun _ _ => ())
      overlapCaseLeaf overlapCaseWalkSteps () (Machine.start overlapCaseCode) = true :=
  walk_of_split_at (paths := overlapCaseFrontier) (n := overlapCaseWalkSteps - overlapCaseSplit)
    (d := overlapCaseSplit) (by decide +kernel)
    (walkAt_of_parts (n := 4) (by decide) fun
      | 0, _ => taken0
      | 1, _ => taken1
      | 2, _ => taken2
      | 3, _ => taken3
      | n + 4, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 n)))

/-- Every interleaving of the case's source executed in order, under the
empty environment with every order open, passes `overlapCasePlainNode` at
each machine and `overlapCasePlainLeaf` where no strand has a step, within
`overlapCaseWalkSteps` steps. -/
theorem overlapCase_walk_plain :
    walk overlapCasePlainCode ({} : Env).unordered overlapCasePlainNode (fun _ _ => ())
      overlapCasePlainLeaf overlapCaseWalkSteps () (Machine.start overlapCasePlainCode) = true := by
  decide +kernel

/-- Under the choice that takes the site, some machine within
`overlapCaseWalkSteps` steps of the start holds 5 in `right` while `left`
still holds 0. -/
theorem overlapCase_reaches_rightBeforeLeft :
    anyWithin overlapCaseCode overlapTaken.unordered rightBeforeLeftTest overlapCaseWalkSteps
      (Machine.start overlapCaseCode) = true := by
  decide +kernel

end Kernel
