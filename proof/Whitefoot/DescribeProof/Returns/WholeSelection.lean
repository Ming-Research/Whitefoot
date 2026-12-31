module

public import Whitefoot.DescribeProof.Returns.OrderedOperands
public import Whitefoot.StateProof.Header.Binder

/-! # From the selected targets to whole operands -/

@[expose] public section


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
    (whole : ∀ e ∈ params, ∀ p ks, e.held = .ref p ks →
      ∀ ts, TableOperand.ref ts ∈ args → ∀ t ∈ ts,
      t.target.selected v (evalAll σ v st) = true → WholeSelection σ st v s t) :
    WholeInputs σ v (evalAll σ v st) st.tyOf s args params := by
  induction order with
  | nil => exact .nil
  | value held ty read _ ih =>
    refine .value held ty read (ih ?_)
    intro e he p ks eq ts mem
    exact whole e (List.mem_cons_of_mem _ he) p ks eq ts (List.mem_cons_of_mem _ mem)
  | @ref _ _ ty ts t e only read typed _ target _ ih =>
    have rest := ih fun entry he p ks eq us mem =>
      whole entry (List.mem_cons_of_mem _ he) p ks eq us (List.mem_cons_of_mem _ mem)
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
        whole e List.mem_cons_self p ks held ts List.mem_cons_self t mem selected p ks read
      exact .ref held only (by simp [TableTarget.place, selected, read, path]) typed before part rest

theorem OrderedOperands.whole {call : TableCall}
    (order : OrderedOperands σ st v s call.operands params)
    (whole : ∀ t ∈ call.targets, t.target.selected v (evalAll σ v st) = true →
      WholeSelection σ st v s t) :
    WholeInputs σ v (evalAll σ v st) st.tyOf s call.operands params := by
  apply whole_of_order order
  intro _ _ _ _ _ ts operand t mem
  exact whole t (List.mem_flatMap.mpr ⟨.ref ts, operand, mem⟩)

/-- Construction rows can read a range, but there is no operand
holding a single window. The range case still uses the unique
selection to show that both operand lookups fail. -/
theorem OrderedOperands.withoutWindows {args : List TableOperand}
    (order : OrderedOperands σ st v s args params) (empty : windowPlaces params = []) :
    WholeInputs σ v (evalAll σ v st) st.tyOf s args params := by
  apply whole_of_order order
  intro e he p ks held
  have mem : p ∈ windowPlaces params := by
    unfold windowPlaces
    exact List.mem_filterMap.mpr ⟨e, he, by simp [held]⟩
  rw [empty] at mem
  exact (List.not_mem_nil mem).elim

end Kernel.DescribeProof.Returns
