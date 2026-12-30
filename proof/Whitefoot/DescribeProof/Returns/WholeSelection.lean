import Whitefoot.DescribeProof.Returns.OrderedOperands
import Whitefoot.StateProof.Header.Binder

/-! # From the selected targets to whole operands -/

namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
  {params : List (RootEntry σ.toRelSetting)}

/-- Only a single-place reference needs a version path. For a range
the selection still exists, but neither lookup produces an operand. -/
def WholeSelection (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store)
    (t : TableTarget) : Prop :=
  ∀ p ks, contentIn (evalAll σ v st) t.src.ref = some (.ref p ks) →
    ∃ q old,
      t.src.versionPath (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v st))) p =
        some q ∧ contentValue (evalAll σ v st) t.before = some old ∧ old.at? q = ownedAt s p

private theorem whole_of_order {args : List TableOperand}
    (order : OrderedOperands σ st v s args params)
    (whole : ∀ ts, TableOperand.ref ts ∈ args → ∀ t ∈ ts,
      t.target.selected v (evalAll σ v st) = true → WholeSelection σ st v s t) :
    WholeInputs σ v (evalAll σ v st) st.tyOf s args params := by
  induction order with
  | nil => exact .nil
  | value held ty read _ ih =>
    exact .value held ty read (ih fun ts mem => whole ts (List.mem_cons_of_mem _ mem))
  | @ref _ _ ty ts t e only read typed _ target _ ih =>
    have rest := ih fun us mem => whole us (List.mem_cons_of_mem _ mem)
    have chosen : t ∈ ts.filter (fun u => u.target.selected v (evalAll σ v st)) := by
      rw [only]
      exact List.mem_singleton_self _
    obtain ⟨mem, selected⟩ := List.mem_filter.mp chosen
    cases held : e.held with
    | owned w =>
      rw [held, StateProof.HeaderBinder.targetAt_owned] at target
      contradiction
    | range base ps ks =>
      refine .range held (by simp [only]) ?_ rest
      intro u hu
      rw [only, List.mem_singleton] at hu
      rw [hu, read, held]
    | ref p ks =>
      rw [held] at read
      obtain ⟨q, old, path, before, part⟩ :=
        whole ts List.mem_cons_self t mem selected p ks read
      exact .ref held only (by simp [TableTarget.place, selected, read, path]) typed before part rest

theorem OrderedOperands.whole {call : TableCall}
    (order : OrderedOperands σ st v s call.operands params)
    (whole : ∀ t ∈ call.targets, t.target.selected v (evalAll σ v st) = true →
      WholeSelection σ st v s t) :
    WholeInputs σ v (evalAll σ v st) st.tyOf s call.operands params := by
  apply whole_of_order order
  intro ts operand t mem
  exact whole t (List.mem_flatMap.mpr ⟨.ref ts, operand, mem⟩)

end Kernel.DescribeProof.Returns
