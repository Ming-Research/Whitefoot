module

public import Whitefoot.OwnProofs.CallEntry
public import Whitefoot.OwnProofs.Exits
public import Whitefoot.OwnProofs.SharesKept

/-!
# The steps that keep the shared targets

Each kind of step keeps `Realized.AllShare`, for every program. A row keeps the
targets its frames share (`SharesKept.after_row`); the theorems here take them
through what the step's control does to the store and the stack.
-/

@[expose] public section


namespace Kernel
namespace StepShares

open RowShares SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-! ## Steps that move the frame along an edge -/

/-- A row that goes on at a node of its function. -/
theorem _root_.Kernel.gotoStepShares : GotoStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have strands := Strands.goto_strands step
  have stored := ControlSame.goto_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 (running_of hfrom hp hm hfr) hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨k, next, edge⟩ := NodeEntry.target at'.atNode at'.control
  exact allShare_moved hfrom hp hm hfr hres at' stored strands id rfl next edge (fun _ _ _ eq => by cases eq)

/-- A row that leaves scopes. -/
theorem _root_.Kernel.scopeExitStepShares : ScopeExitStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs es rs n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨ps, strands⟩ := Strands.scopeExit_strands step
  have stored := ControlSame.scopeExit_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 (running_of hfrom hp hm hfr) hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨k, next, edge⟩ := ScopeExit.next_of_scopeExit (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  exact allShare_moved hfrom hp hm hfr hres at' stored strands id rfl next edge (fun _ _ _ eq => by cases eq)

/-- The node an atomic statement's end goes on at. -/
theorem next_of_atomicEnd {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {a : AState Ty} {node : Node Ty} {act : ActId} {n : P}
    (atNode : c.body.nodes[c.node]? = some node)
    (control : controlMatches c fn prog nodeOf val a node.evs store act (.atomicEnd n) = true) :
    (∃ x, node.evs.getLast? = some (.atomicEnd x)) ∧
      ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  replace control := (Bool.and_eq_true_iff.mp control).2
  split at control
  · rename_i x last
    refine ⟨⟨x, last⟩, ?_⟩
    simp only [atNode, Option.map_some, Option.getD_some] at control
    cases next : nodeOf n with
    | none => simp [next] at control
    | some pair =>
      obtain ⟨g, k⟩ := pair
      simp only [next, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at control
      exact ⟨k, by rw [control.1], control.2⟩
  · cases control

/-- A row that completes an atomic statement. -/
theorem _root_.Kernel.atomicEndStepShares : AtomicEndStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨ps, strands⟩ := Strands.ctlAtomicEnd_strands step
  have stored := ControlSame.atomicEnd_store step
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of_outside hfrom.1 (running_of hfrom hp hm hfr) hres
  have id := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨⟨x, last⟩, k, next, edge⟩ := next_of_atomicEnd (c := ctxAt R.tc (R.pr fn) b j) at'.atNode at'.control
  exact allShare_moved hfrom hp hm hfr hres at' stored strands id rfl next edge (fun _ _ _ eq => by cases eq)

end StepShares
end Kernel
