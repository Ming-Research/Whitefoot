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
public import Whitefoot.ThirdCaseProof.Construction
public import Whitefoot.Walk

/-! A completed execution for the empty caller. The walk checks the argument
even though the host returns the same value for every argument. -/

@[expose] public section

namespace Kernel
namespace HeapCase

def expectedReply (out : Held) : String × List Owned × Nat × Held × List Held :=
  (exitFn.name, [.int 8 false 12], 0, out, [])

theorem reply_mem {m : M} {e : Event} (mem : e ∈ m.trace.toList)
    {n : Int} {k : Nat} {out : Held} {ws : List Held} {acc : List Access}
    (kind : e.kind = .hostNow exitFn.name [.int 8 false n] k out ws acc) :
    (exitFn.name, [.int 8 false n], k, out, ws) ∈ replies m := by
  apply List.mem_filterMap.mpr
  exact ⟨e, mem, by simp [kind]⟩

def historyCheck (m : M) : Bool :=
  (replies m).all fun r => decide (r = expectedReply (.owned (exitStatusValue 12)))

theorem history_of_check {m : M} (h : historyCheck m = true) : StatusHistory m := by
  intro e mem n k out ws acc kind
  simp only [historyCheck, List.all_eq_true, decide_eq_true_eq] at h
  have eq := h _ (reply_mem mem kind)
  simp only [expectedReply, Prod.mk.injEq, List.cons.injEq, Owned.int.injEq,
    true_and, and_true] at eq
  obtain ⟨rfl, _, rfl, rfl⟩ := eq
  exact ⟨rfl, rfl⟩

def collect (ms : List M) (m : M) := m :: ms

theorem collected_execution {l : Linked} {env : Env} {a m n : M} {w : List StepSource}
    (path : Confluence.Path (stepAt l.code env) m w n) (ms : List M)
    (ex : ExecutionFrom l.code env a (m :: ms)) :
    ∃ tail, carryAlong l.code env collect (m :: ms) m w = n :: tail ∧
      ExecutionFrom l.code env a (n :: tail) := by
  induction path generalizing ms with
  | nil => exact ⟨ms, rfl, ex⟩
  | cons x y z src rest step _ ih =>
    rw [carryAlong_cons step]
    exact ih (x :: ms) ⟨⟨src, step⟩, ex⟩

def finished (ms : List M) (m : M) : Bool :=
  decide (m.ended = some [.owned (exitStatusValue 12)] ∧ m.endedByHost = false ∧
    ownership (fromStart ms) = true ∧ replies m = [expectedReply (.owned (exitStatusValue 12))])

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem normalWalk :
    walk (program (normal 12).inputs).code (normal 12) historyCheck collect finished 48
      [startWith (program (normal 12).inputs).code {}] (startWith (program (normal 12).inputs).code {}) = true := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.instantiateMVars (← goal.getType)
    let some (_, lhs, _) := type.headBeta.eq? |
      Lean.throwError "expected an equation"
    let env ← Lean.getEnv
    let mut x := lhs
    let mut names : List Lean.Name := []
    for _ in [:80] do
      let .ok y := Lean.Kernel.whnf env (← Lean.getLCtx) x | break
      if let .proj name _ base := y.getAppFn then
        names := name :: names
        x := base
        continue
      let .const name _ := y.getAppFn | break
      if name == ``Bool.true then break
      names := name :: names
      let some (.recInfo info) := env.find? name | break
      let some major := y.getAppArgs[info.getMajorIdx]? | break
      x := major
    if !names.isEmpty then Lean.throwError (toString names)
    goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))

end HeapCase
open HeapCase

theorem thirdCaseNormal : ThirdCaseNormal := by
  let env := normal 12
  let l := program env.inputs
  let a := startWith l.code {}
  have checked : walk l.code env historyCheck collect finished 48 [a] a = true := normalWalk
  refine ⟨⟨12, by decide, by decide, rfl⟩, l, link_program env.inputs, ?_, ?_⟩
  · exact fun _ hr => history_of_check (walk_reaches checked hr)
  obtain ⟨m, reach, final⟩ := walk_ends checked (.refl a)
  obtain ⟨w, path⟩ := reaches_iff_path.mp reach
  obtain ⟨tail, carried, ex⟩ := collected_execution (l := l) (a := a) path [] rfl
  have leaf := walk_final checked path final
  rw [carried] at leaf
  simp only [finished, decide_eq_true_eq] at leaf
  exact ⟨m, tail, ex, leaf⟩

#print axioms thirdCaseNormal

end Kernel
