module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.ShareCommon
import all Whitefoot.LayoutSearch
import all Init.Data.Int.Repr
import all Init.Data.String.Search
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Whitefoot.ArrayRows
public import Whitefoot.ThirdCaseProof.Simulation

/-! Compare the argument and result at every machine, leaving the byte
returned by the host symbolic. -/

@[expose] public section

namespace Kernel.HeapCase

variable {l : Linked} {env : Env} {start : EntryStart} {m : M} {run tail : List M}

theorem scan_contains {k : Nat} {prev : List M}
    (checked : scan l env start.act.2 (k+1) m prev = some run) (args : start.args = []) :
    ∀ x ∈ m :: prev, x ∈ run := by
  induction k generalizing m prev with
  | zero =>
    rcases (scan_step args checked).2.2.2 with ⟨_, rfl, _⟩ | ⟨_, _, _, rest⟩
    · exact fun _ h => h
    · cases rest
  | succ k ih =>
    rcases (scan_step args checked).2.2.2 with ⟨_, rfl, _⟩ | ⟨_, _, _, rest⟩
    · exact fun _ h => h
    · exact fun x h => ih rest x (List.mem_cons_of_mem _ h)

def observed (m : M) := (replies m, m.ended)

def predicted (env : Env) (m : M) :=
  let out := env.inputs.hostOutcome [] 0
  let called := [expectedReply out]
  if m.ended.isSome then (called, some [out])
  else (if (replies m).isEmpty then [] else called, none)

def Predictions (env : Env) (start : EntryStart) : Prop :=
  let run := comparison (linkedProgram env.inputs) env start
  run.map (List.map observed) = run.map (List.map (predicted env))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem predictions_responding (env : Env) (z : Int)
    (caller : List (String × Owned)) (objects : List StartObject) :
    Predictions (responding env z) { caller, objects } := by
  cases caller
  · cases objects <;> run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_, lhs, _) := (← Lean.Meta.whnf (← goal.getType)).eq?
        | throwError "expected an equality"
      goal.assign (← Lean.Meta.mkEqRefl lhs)
  · run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_, lhs, _) := (← Lean.Meta.whnf (← goal.getType)).eq?
        | throwError "expected an equality"
      goal.assign (← Lean.Meta.mkEqRefl lhs)

theorem predictions (allowed : InputsAllowed env) (args : start.args = [])
    (full : comparison (linkedProgram env.inputs) env start = some run) :
    ∀ x ∈ run, observed x = predicted env x := by
  have eq : Predictions env start := by
    obtain ⟨z, _, _, out⟩ := allowed
    obtain ⟨xs, caller, objects⟩ := start
    change xs = [] at args
    subst xs
    rw [← responding_eq env z out]
    exact predictions_responding env z caller objects
  simp only [Predictions, full, Option.map_some, Option.some.injEq] at eq
  exact List.map_inj_left.mp eq

theorem prefix_answer (args : start.args = []) (full : comparison l env start = some run)
    (matchesRun : ∀ x ∈ run, observed x = predicted env x)
    (p : Prefix l env start m tail) : Answer env m := by
  obtain ⟨k, x, xs, _, rfl, _, checked⟩ := prefix_scan args full p
  have eq := matchesRun x (scan_contains checked args x List.mem_cons_self)
  simp only [Answer, extend_replies args]
  change (∀ r ∈ replies x, r = _) ∧ (x.ended.isSome → replies x = _ ∧ x.ended = _)
  cases he : x.ended with
  | none =>
    cases hr : replies x with
    | nil => simp
    | cons r rs =>
      simp [observed, predicted, he, hr] at eq
      simp [eq]
  | some vs =>
    simp [observed, predicted, he] at eq
    simp [eq]

end Kernel.HeapCase

namespace Kernel
open HeapCase

theorem thirdCaseStatus : ThirdCaseStatus := by
  intro env allowed start _ args
  obtain ⟨run, full⟩ := Option.isSome_iff_exists.mp (comparison_complete allowed args)
  refine ⟨linkedProgram env.inputs, link_program env.inputs, ?_⟩
  intro m reach
  obtain ⟨xs, p⟩ := compareReach (fun _ _ h => (prefix_properties args full h).2.1) reach
  exact p.status fun _ _ h => prefix_answer args full (predictions allowed args full) h

#print axioms thirdCaseStatus

end Kernel
