import Whitefoot.SiteStates
import Whitefoot.StateProof.JudgedViews
import Whitefoot.StateProof.Bounds

/-! # Operand intervals in the independent state of a member -/

namespace Kernel

open StateProof

variable {σ : StateSetting} {s : State σ} {a : ArrivalAt σ} {v : SValuation}

/-- Both bounds come from the same interpretation as the integer. A missing
theory bound leaves just the bound of the integer type. -/
theorem basisInterval_mem (laws : StateLaws σ) (wf : s.WellFormed = true)
    (cover : CoversUnder σ s a v) (fold : StoresFold a)
    {x : String} {t : IntTy} {z : Int} {I : Itv} (value : s.isVal (s.canon x) = true)
    (held : OperandHolds σ s v x (.owned (t.val z))) (typed : t.mem z = true)
    (read : basisInterval s x t = some I) : I.mem z = true := by
  let fr := frameOf σ s (evalAll σ v s) a.entry a.store a.history
  let fs := s.plainRels ++ rangeRels σ s [s.canon x]
  obtain ⟨n, hn, name, sv, kind⟩ := isVal_mem value
  have truth : ∀ r ∈ fs, evalRel σ.toRelSetting fr r = some true := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨fact, hfact, e⟩ := List.mem_filterMap.mp hr
      obtain ⟨member, plain⟩ := List.mem_filter.mp hfact
      obtain ⟨cond, route⟩ := Bool.and_eq_true_iff.mp plain
      have yes := (cover.2.2.2.2 fact member (by rw [List.isEmpty_iff.mp cond]; rfl)).1
        (by unfold Fact.Selected; rw [Option.isNone_iff_eq_none.mp route]; trivial)
      cases q : fact.stated <;> rw [q] at e yes
      · cases e
        exact yes
      · cases e
    · obtain ⟨y, hy, hr⟩ := List.mem_flatMap.mp hr
      rw [List.mem_singleton.mp hy, ← name, tyOf_of_mem (wf_parts wf).1 hn] at hr
      obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hr
      have yes := typeFacts_hold laws wf v a.entry a.store a.history hn kind g hg
      cases g with
      | rel r' => cases e; exact yes
      | range _ => cases e
  have operand : evalVal σ.toRelSetting fr (.name (s.canon x)) = some (.int z) := by
    have content := held.1
    rw [← name] at content ⊢
    obtain ⟨en, he, hv⟩ := Bounds.frame_entry v wf a.entry a.store a.history hn kind content
    rw [Bounds.evalVal_name (f := fr) rfl he, hv]
    rfl
  have bound : ∀ e w k, evalVal σ.toRelSetting fr e = some (.int w) →
      σ.theorySup fs e = some k → w ≤ k := by
    intro e w k ev sup
    have le := laws.sup_holds fs e k fr (Bounds.constants_read wf fold) sup truth
    simpa [evalRel, ev, evalVal, Cmp.eval] using le
  have neg := evalVal_sub_int (a := tK 0) (x := 0) rfl operand
  unfold basisInterval at read
  split at read
  · cases read
  cases read
  obtain ⟨lo, hi⟩ := IntTy.mem_iff.mp typed
  apply Itv.mem_iff.mpr
  constructor
  · change ((σ.theorySup fs (.sub (tK 0) (.name (s.canon x)))).map (- ·)).getD t.lo ≤ z
    cases eq : σ.theorySup fs (.sub (tK 0) (.name (s.canon x))) with
    | none => exact lo
    | some k =>
      have h := bound _ _ _ neg eq
      change -k ≤ z
      omega
  · change z ≤ (σ.theorySup fs (.name (s.canon x))).getD t.hi
    cases eq : σ.theorySup fs (.name (s.canon x)) with
    | none => exact hi
    | some k => exact bound _ _ _ operand eq

end Kernel
