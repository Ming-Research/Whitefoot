module

public import Whitefoot.ObligationProblem.ModelProof

/-!
# What holds where a relation is true

A true relation gives its literal, and an equality of two values the
equalities of their fields, payload fields and tags (`trueTr_hold`): two
values that compare equal are one tree but for the widths of their integers,
and none of these reads a width.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

variable {σ : StateSetting}

/-! ## Relations -/

/-- Two terms' values that a relation says are equal are the same value. -/
def EqualTo (f : RelFrame σ.toRelSetting) (a b : Term) : Prop :=
  ∀ w w', evalVal σ.toRelSetting f a = some (Val.ofOwned w) → evalVal σ.toRelSetting f b = some (Val.ofOwned w') →
    w.same w' = true

theorem cmp_equal {f : RelFrame σ.toRelSetting} {a b : Term}
    (h : evalRel σ.toRelSetting f (.cmp .eq a b) = some true) :
    (∃ x, evalVal σ.toRelSetting f a = some x) ∧ (∃ x, evalVal σ.toRelSetting f b = some x) ∧ EqualTo f a b := by
  simp only [evalRel] at h
  cases ha : evalVal σ.toRelSetting f a with
  | none => simp [ha] at h
  | some x =>
    cases hb : evalVal σ.toRelSetting f b with
    | none => cases x <;> simp [ha, hb] at h
    | some y =>
      refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun w w' hw hw' => ?_⟩
      rw [ha] at hw
      rw [hb] at hw'
      have hw := Option.some.inj hw
      have hw' := Option.some.inj hw'
      cases x with
      | int m =>
        cases y with
        | int n =>
          simp only [ha, hb, Cmp.eval, Option.some.injEq, decide_eq_true_eq] at h
          exact equal_of_ints hw.symm hw'.symm h
        | other _ => simp [ha, hb] at h
      | other o =>
        cases y with
        | int n => simp [ha, hb] at h
        | other o' =>
          simp only [ha, hb, Option.some.injEq] at h
          have h1 : o = o' := eqValue_same o o' h
          rw [ofOwned_other hw.symm, ofOwned_other hw'.symm, h1]
          exact same_refl _

theorem paired_equal {f : RelFrame σ.toRelSetting} {a b : Term}
    (h : evalRel σ.toRelSetting f (.paired a b) = some true) :
    (∃ x, evalVal σ.toRelSetting f a = some x) ∧ (∃ x, evalVal σ.toRelSetting f b = some x) ∧ EqualTo f a b := by
  simp only [evalRel] at h
  cases ha : evalVal σ.toRelSetting f a with
  | none => simp [ha] at h
  | some x =>
    cases hb : evalVal σ.toRelSetting f b with
    | none => cases x <;> simp [ha, hb] at h
    | some y =>
      refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun w w' hw hw' => ?_⟩
      rw [ha] at hw
      rw [hb] at hw'
      have hw := Option.some.inj hw
      have hw' := Option.some.inj hw'
      cases x with
      | int m =>
        cases y with
        | int n =>
          simp only [ha, hb, Option.some.injEq, beq_iff_eq] at h
          exact equal_of_ints hw.symm hw'.symm h
        | other _ => simp [ha, hb] at h
      | other o =>
        cases y with
        | int n => simp [ha, hb] at h
        | other o' =>
          simp only [ha, hb, Option.some.injEq] at h
          rw [ofOwned_other hw.symm, ofOwned_other hw'.symm]
          exact h

variable {E : Env σ} {C : Ctx} {f : RelFrame σ.toRelSetting} {I : Interp}

theorem equalTr_hold (laws : StateLaws σ) (R : Reading E C f I) {a b : Term} {ls : List Lit}
    (h : equalTr E C a b = .ok ls) (hab : (∃ x, evalVal σ.toRelSetting f a = some x) ∧
      (∃ x, evalVal σ.toRelSetting f b = some x) ∧ EqualTo f a b) : ∀ l ∈ ls, l.holds I := by
  unfold equalTr at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have X := termTr_den laws R a x hx
  have Y := termTr_den laws R b y hy
  split at h
  · next v p ty v' p' ty' hsx hsy =>
    split at h
    · next hty =>
      have hty := laws.same_ty _ _ hty
      subst hty
      have AX := X.part hsx
      have AY := Y.part hsy
      obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩, heq⟩ := hab
      have hru := hu
      have hru' := hu'
      rw [AX.val] at hru
      rw [AY.val] at hru'
      obtain ⟨c, t, e, w, h1, h2, rfl⟩ := valueOf_some hru
      obtain ⟨c', t', e', w', h1', h2', rfl⟩ := valueOf_some hru'
      have hs := heq w w' hu hu'
      have S := ((AX.read _ _ _ h1).2.2 w h2).1
      have S' := ((AY.read _ _ _ h1').2.2 w' h2').1
      intro l hl
      obtain ⟨q, hq, h3⟩ := tr_mapM_mem h hl
      have hq := (List.mem_filter.1 hq).2
      obtain ⟨i, hi, h3⟩ := bind_ok h3
      obtain ⟨j, hj, h3⟩ := bind_ok h3
      cases pure_ok h3
      have e1 : I.val i = leaf σ E.labels (q.map (Der.Step.val I.val)) w ty := by
        rw [R.read hi, List.map_append]
        exact S _
      have e2 : I.val j = leaf σ E.labels (q.map (Der.Step.val I.val)) w' ty := by
        rw [R.read hj, List.map_append]
        exact S' _
      simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, e1, e2,
        leaf_same I.val q w w' ty hs hq]
      omega
    · cases h
  · cases h

theorem skip_ok {α : Type} {t : Tr σ α} {o : Option α} (h : skip t = .ok o) : ∀ x, o = some x → t = .ok x := by
  intro x hx
  subst hx
  unfold skip at h
  split at h
  · cases h
    rfl
  · cases h
  · cases h

theorem besideTr_hold (laws : StateLaws σ) (R : Reading E C f I) {a b : Term} {ls : List Lit}
    (h : besideTr E C a b = .ok ls) (hab : (∃ x, evalVal σ.toRelSetting f a = some x) ∧
      (∃ x, evalVal σ.toRelSetting f b = some x) ∧ EqualTo f a b) : ∀ l ∈ ls, l.holds I := by
  unfold besideTr at h
  obtain ⟨x, _, h⟩ := bind_ok h
  obtain ⟨y, _, h⟩ := bind_ok h
  split at h
  · cases pure_ok h
    intro l hl
    cases hl
  · obtain ⟨o, ho, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    cases o with
    | none => cases hl
    | some ms => exact equalTr_hold laws R (skip_ok ho ms rfl) hab l hl

theorem wholeTr_hold (laws : StateLaws σ) (R : RelReading E C f I) (hneeds : C.needs = false) (r : Rel) (ls : List Lit)
    (h : wholeTr E C r = .ok ls) (ht : evalRel σ.toRelSetting f r = some true) : ∀ l ∈ ls, l.holds I := by
  unfold wholeTr at h
  obtain ⟨o, ho, h⟩ := bind_ok h
  cases o with
  | some x =>
    obtain ⟨h1, h2⟩ := (relTr_den laws R r x (skip_ok ho x rfl)).truth (.inl hneeds) true ht
    have own : ∀ l ∈ x.lit :: x.made, l.holds I := by
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact h1.2 rfl
      · exact h2 l hl
    dsimp only at h
    split at h
    · obtain ⟨ms, hms, h⟩ := bind_ok h
      cases pure_ok h
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact own l hl
      · exact besideTr_hold laws R.toReading hms (cmp_equal ht) l hl
    · cases pure_ok h
      exact own
  | none =>
    dsimp only at h
    split at h
    · exact equalTr_hold laws R.toReading h (cmp_equal ht)
    · exact equalTr_hold laws R.toReading h (paired_equal ht)
    · obtain ⟨x, hx, rfl⟩ := map_ok h
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact holds_under.2 fun hh => (((rowIsV_den laws R hx hh).1 true ht).1).2 rfl
      · rw [List.mem_singleton.1 hl]
        exact holds_under.2 fun hh => ((rowIsV_den laws R hx hh).1 true ht).2
    · obtain ⟨x, hx, rfl⟩ := map_ok h
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact holds_under.2 fun hh => ((floatQueryFact_den laws R hx hh).2 ht).1
      · rw [List.mem_singleton.1 hl]
        exact holds_under.2 fun hh => ((floatQueryFact_den laws R hx hh).2 ht).2
    · cases h

/-- What a relation's translation says of it where it is true holds. -/
theorem trueTr_hold (laws : StateLaws σ) (R : RelReading E C f I) (hneeds : C.needs = false) :
    ∀ (r : Rel) (ls : List Lit), trueTr E C r = .ok ls → evalRel σ.toRelSetting f r = some true → ∀ l ∈ ls, l.holds I := by
  intro r
  induction r with
  | truth2 k a b iha ihb =>
    cases k with
    | band =>
      intro ls h ht
      unfold trueTr at h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨y, hy, h⟩ := bind_ok h
      cases pure_ok h
      have hab : evalRel σ.toRelSetting f a = some true ∧ evalRel σ.toRelSetting f b = some true := by
        simp only [evalRel] at ht
        split at ht
        · next p q hp hq =>
          simp only [Option.some.injEq, Bool.and_eq_true] at ht
          rw [hp, hq, ht.1, ht.2]
          exact ⟨rfl, rfl⟩
        · cases ht
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · cases x with
        | none => cases hl
        | some xs => exact iha xs (skip_ok hx xs rfl) hab.1 l hl
      · cases y with
        | none => cases hl
        | some ys => exact ihb ys (skip_ok hy ys rfl) hab.2 l hl
    | _ => exact fun ls h => wholeTr_hold laws R hneeds _ ls (by unfold trueTr at h; exact h)
  | _ => exact fun ls h => wholeTr_hold laws R hneeds _ ls (by unfold trueTr at h; exact h)

end Kernel.ObligationProblem
