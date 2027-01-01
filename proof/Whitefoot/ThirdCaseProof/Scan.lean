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
public import Whitefoot.ThirdCaseProof.Steps
public import Whitefoot.ThirdCaseProof.Trace

/-! The comparison run keeps the execution's inputs open. A successful
scan reaches the entry return before its fuel runs out. Its result is the
whole history, newest machine first. -/

@[expose] public section

namespace Kernel.HeapCase

def rootCheck (m : M) : Bool :=
  (m.strands.all fun st => st.id.isEmpty && match st.mode with
    | .run => true
    | _ => false) && (m.originOf []).isEmpty && m.trace.toList.all (fun e => e.strand == [])

def orderedEffects (es : List Effect) : Bool :=
  decide (es = [] ∨ es = [.host] ∨ es = [.host, .ending])

def scan (l : Linked) (env : Env) (base : Nat) : Nat → M → List M → Option (List M)
  | 0, _, _ => none
  | k + 1, m, prev =>
    if rootCheck m then
      if m.ended.isSome then some (m :: prev)
      else
        match stepStrand l.code env.noExhaustion m [] with
        | .next n es =>
          if localStep base l m && orderedEffects es then
            scan l env base k (commit n es) (m :: prev)
          else none
        | _ => none
    else none

def comparison (l : Linked) (env : Env) (start : EntryStart) :=
  scan l env start.act.2 100 (baseMachine l start) []

/-- Expose the constructor of the reply at the one input named by
InputsAllowed, keeping the byte itself a variable. -/
def responding (env : Env) (z : Int) : Env :=
  let reply : StrandId → Nat → Held := fun s k =>
    if s.isEmpty && k == 0 then .owned (exitStatusValue z) else env.inputs.hostOutcome s k
  { env with inputs := { env.inputs with hostOutcome := reply } }

theorem responding_eq (env : Env) (z : Int)
    (h : env.inputs.hostOutcome [] 0 = .owned (exitStatusValue z)) : responding env z = env := by
  have same : (responding env z).inputs.hostOutcome = env.inputs.hostOutcome := by
    funext s k
    simp only [responding]
    split
    · rename_i key
      simp at key
      obtain ⟨rfl, rfl⟩ := key
      exact h.symm
    · rfl
  unfold responding
  change { env with inputs := { env.inputs with hostOutcome := (responding env z).inputs.hostOutcome } } = _
  rw [same]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem comparison_responding (env : Env) (z : Int)
    (caller : List (String × Owned)) (objects : List StartObject) :
    let e := responding env z
    (comparison (linkedProgram e.inputs) e { caller, objects }).isSome = true := by
  -- The entry activation and the initial counts depend on these two
  -- emptiness tests. The kernel checks each branch with the lists open.
  cases caller with
  | nil =>
    cases objects <;> run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))
  | cons =>
    run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))

theorem comparison_complete {env : Env} (allowed : InputsAllowed env)
    {start : EntryStart} (args : start.args = []) :
    (comparison (linkedProgram env.inputs) env start).isSome = true := by
  obtain ⟨z, _, _, out⟩ := allowed
  obtain ⟨xs, caller, objects⟩ := start
  change xs = [] at args
  subst xs
  rw [← responding_eq env z out]
  exact comparison_responding env z caller objects

end Kernel.HeapCase
