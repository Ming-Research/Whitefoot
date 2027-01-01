module

import all Init.ShareCommon
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseStatements

@[expose] public section

namespace Kernel.HeapCase

set_option maxHeartbeats 4000000

def linked : Linked := (link thirdCaseSource (normal 12).inputs).get (by decide +kernel)

theorem link_eq : link thirdCaseSource (normal 12).inputs = some linked :=
  (Option.some_get _).symm

/-- Enumerate the actual lists, including every statement nested in the loop. -/
private theorem cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (head : P x) (tail : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  simpa only [List.forall_mem_cons] using And.intro head tail

private theorem nil {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y := by simp

private theorem headers : HeadersRead linked.src linked.prm (stateParams linked) := by
  unfold HeadersRead
  repeat' first | apply nil | apply cons
  all_goals exact ⟨_, rfl, rfl⟩

private theorem locals : LocalsRead linked.src linked.prm (stateParams linked) := by
  unfold LocalsRead
  repeat' first | apply nil | apply cons
  all_goals
    first
    | rw [if_pos (by rfl)]
      exact ⟨_, rfl, rfl⟩
    | rw [if_neg (by decide +kernel)]
      rfl

theorem reading : ThirdCaseReading :=
  ⟨linked, link_eq, headers, locals, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- No source construct here consumes a concurrency typing answer. -/
theorem contextInputs :
    startingCallsOf linked.prm linked.src firstCaseTyping = [] ∧
    atomicStmtsOf linked.prm linked.src firstCaseTyping = [] ∧
    shareCasesOf linked.prm linked.src firstCaseTyping = [] ∧
    repeatableBodiesOf linked.prm linked.src firstCaseTyping = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem contexts : ThirdCaseContexts := by
  refine ⟨linked, link_eq, ?_, ?_, ?_⟩
  · obtain ⟨starts, atoms, shares, reps⟩ := contextInputs
    simp [sourceRejections, starts, atoms, shares, reps]
  · unfold SeparationsRead
    repeat' first | apply nil | apply cons
    all_goals rfl
  · repeat' first | apply nil | apply cons
    all_goals rfl

/-- The linked source names the same two specializations, local helper
and process function as the calls of main. -/
theorem linkedCalls :
    (sym linked).owedCalls.map (fun (_, _, i) => i.callee) =
      ["box_slots_new#0", "place_back#1", "total", exitFn.name] := by
  decide +kernel

end Kernel.HeapCase
