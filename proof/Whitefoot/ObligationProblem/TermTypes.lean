module

public import Whitefoot.ObligationProblem.Evaluated

/-!
# The type of a term that has a value

A term with a value has in a frame the type that any assignment which agrees
with the frame's names gives it (`val_ty`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

/-! ## Types of the terms that have a value -/

section Types

variable {τ : RelSetting} {f : RelFrame τ} {T : String → Option τ.Ty}

/-- A read's type in a frame is the one another assignment gives it, where the
two agree on each name both know. -/
theorem read_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (t : Term) (e : Bool) (a : τ.Ty) (r : ReadSoFar τ), typeOf τ T t = some a →
      readAt τ f e t = some r → typeOf τ f.tyOf t = some a
  | .name x, e, a, r, h, hr => by
    simp only [typeOf] at h ⊢
    have hs : ∃ b, f.tyOf x = some b := by
      simp only [readAt] at hr
      unfold RelFrame.tyOf
      cases hb : List.lookup x f.bound with
      | some z => exact ⟨_, rfl⟩
      | none =>
        cases hl : f.lookup x with
        | some e' => exact ⟨_, rfl⟩
        | none =>
          rw [hb, hl] at hr
          cases hc : τ.constant x with
          | some p => exact ⟨_, rfl⟩
          | none => simp [constRead, hc] at hr
    obtain ⟨b, hb⟩ := hs
    rw [hb, hT x b a hb h]
  | .entry t, e, a, r, h, hr => by
    rw [rel_readAt_entry] at hr
    obtain ⟨r', h1, _⟩ := rel_map_some hr
    simp only [typeOf] at h ⊢
    exact read_ty hT t true a r' h h1
  | .field t fl, e, a, r, h, hr => by
    rw [rel_readAt_field] at hr
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    simp only [typeOf] at h ⊢
    obtain ⟨b, h2, h3⟩ := rel_bind_some h
    rw [read_ty hT t e b r' h2 h1]
    exact h3
  | .payload t v fl, e, a, r, h, hr => by
    rw [rel_readAt_payload] at hr
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    simp only [typeOf] at h ⊢
    obtain ⟨b, h2, h3⟩ := rel_bind_some h
    rw [read_ty hT t e b r' h2 h1]
    exact h3
  | .deref t, e, a, r, h, hr => by
    rw [rel_readAt_deref] at hr
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    simp only [typeOf] at h ⊢
    obtain ⟨b, h2, h3⟩ := rel_bind_some h
    rw [read_ty hT t e b r' h2 h1]
    exact h3
  | .index t i, e, a, r, h, hr => by
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at hr; cases hr
    | some z =>
      rw [rel_readAt_index_some τ f hz] at hr
      obtain ⟨r', h1, _⟩ := rel_bind_some hr
      simp only [typeOf] at h ⊢
      obtain ⟨b, h2, h3⟩ := rel_bind_some h
      rw [read_ty hT t e b r' h2 h1]
      exact h3
  | .lit .., _, _, _, _, hr => by simp [readAt] at hr
  | .flt .., _, _, _, _, hr => by simp [readAt] at hr
  | .measure .., _, _, _, _, hr => by simp [readAt] at hr
  | .row .., _, _, _, _, hr => by simp [readAt] at hr
  | .add .., _, _, _, _, hr => by simp [readAt] at hr
  | .sub .., _, _, _, _, hr => by simp [readAt] at hr
  | .mul .., _, _, _, _, hr => by simp [readAt] at hr

theorem measure_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) {t : Term} {m : String}
    {e : Bool} {a : τ.Ty} {r : ReadSoFar τ} (h : typeOf τ T (.measure t m) = some a)
    (hr : readAt τ f e t = some r) : typeOf τ f.tyOf (.measure t m) = some a := by
  simp only [typeOf] at h ⊢
  obtain ⟨b, h2, h3⟩ := rel_bind_some h
  rw [read_ty hT t e b r h2 hr]
  exact h3

theorem entry_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (t : Term) (a : τ.Ty) (v : Val), typeOf τ T t = some a →
      evalVal τ f (.entry t) = some v → typeOf τ f.tyOf t = some a
  | .entry t, a, v, h, hv => by
    rw [rel_evalVal_entry_entry] at hv
    simp only [typeOf] at h ⊢
    exact entry_ty hT t a v h hv
  | .measure t m, a, v, h, hv => by
    rw [rel_evalVal_entry_measure] at hv
    obtain ⟨r, hr⟩ := read_of_measure hv
    exact measure_ty hT h hr
  | .name x, a, v, h, hv => by
    have hv' : ((readAt τ f true (.name x)).bind fun (c, _, _) => c.value?).map Val.ofOwned = some v := by
      simpa only [evalVal] using hv
    obtain ⟨w, h1, _⟩ := rel_map_some hv'
    obtain ⟨r, h2, _⟩ := rel_bind_some h1
    exact read_ty hT _ true a r h h2
  | .field t fl, a, v, h, hv => by
    rw [rel_evalVal_entry_field] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .payload t vn fl, a, v, h, hv => by
    rw [rel_evalVal_entry_payload] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .deref t, a, v, h, hv => by
    rw [rel_evalVal_entry_deref] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .index t i, a, v, h, hv => by
    rw [rel_evalVal_entry_index] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .lit .., _, _, _, hv => by rw [rel_evalVal_entry_lit] at hv; cases hv
  | .flt .., _, _, _, hv => by rw [rel_evalVal_entry_flt] at hv; cases hv
  | .row .., _, _, _, hv => by rw [rel_evalVal_entry_row] at hv; cases hv
  | .add .., _, _, _, hv => by rw [rel_evalVal_entry_add] at hv; cases hv
  | .sub .., _, _, _, hv => by rw [rel_evalVal_entry_sub] at hv; cases hv
  | .mul .., _, _, _, hv => by rw [rel_evalVal_entry_mul] at hv; cases hv

mutual
/-- `read_ty` of any term that has a value. -/
theorem val_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (t : Term) (a : τ.Ty) (v : Val), typeOf τ T t = some a →
      evalVal τ f t = some v → typeOf τ f.tyOf t = some a
  | .lit .., _, _, h, _ => by simpa only [typeOf] using h
  | .flt .., _, _, h, _ => by simpa only [typeOf] using h
  | .name x, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    have hs : ∃ b, f.tyOf x = some b := by
      simp only [evalVal] at hv
      unfold RelFrame.tyOf
      cases hb : List.lookup x f.bound with
      | some z => exact ⟨_, rfl⟩
      | none =>
        cases hl : f.lookup x with
        | some e' => exact ⟨_, rfl⟩
        | none =>
          cases hc : τ.constant x with
          | some p => exact ⟨_, rfl⟩
          | none =>
            rw [hb, hl] at hv
            simp [constRead, hc] at hv
    obtain ⟨b, hb⟩ := hs
    rw [hb, hT x b a hb h]
  | .entry t, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    exact entry_ty hT t a v h hv
  | .field t fl, a, v, h, hv => by
    rw [rel_evalVal_field] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .payload t vn fl, a, v, h, hv => by
    rw [rel_evalVal_payload] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .deref t, a, v, h, hv => by
    rw [rel_evalVal_deref] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .index t i, a, v, h, hv => by
    rw [rel_evalVal_index] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .measure t m, a, v, h, hv => by
    rw [rel_evalVal_measure] at hv
    obtain ⟨r, hr⟩ := read_of_measure hv
    exact measure_ty hT h hr
  | .row r tys args, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : tys.mapM τ.named with
    | none => simp [h1] at h
    | some ts =>
      cases h2 : typesOf τ T args with
      | none => simp [h1, h2] at h
      | some ats =>
        cases h3 : evalVals τ f args with
        | none =>
          rw [h1, h3] at hv
          cases h4 : typesOf τ f.tyOf args <;> simp [h4] at hv
        | some vs =>
          rw [h1, h2] at h
          rw [vals_ty hT args ats vs h2 h3]
          exact h
  | .add x y, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : (evalVal τ f x).bind Val.asInt with
    | none => rw [h1] at hv; simp at hv
    | some z =>
      obtain ⟨w, hw⟩ := int_of_some h1
      exact val_ty hT x a w h hw
  | .sub x y, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : (evalVal τ f x).bind Val.asInt with
    | none => rw [h1] at hv; simp at hv
    | some z =>
      obtain ⟨w, hw⟩ := int_of_some h1
      exact val_ty hT x a w h hw
  | .mul x y, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : (evalVal τ f x).bind Val.asInt with
    | none => rw [h1] at hv; simp at hv
    | some z =>
      obtain ⟨w, hw⟩ := int_of_some h1
      exact val_ty hT x a w h hw

theorem vals_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (ts : Terms) (as : List τ.Ty) (vs : List Val), typesOf τ T ts = some as →
      evalVals τ f ts = some vs → typesOf τ f.tyOf ts = some as
  | .nil, _, _, h, _ => by simpa only [typesOf] using h
  | .cons t r, as, vs, h, hv => by
    simp only [typesOf] at h ⊢
    simp only [evalVals] at hv
    cases h1 : typeOf τ T t with
    | none => simp [h1] at h
    | some a =>
      cases h2 : typesOf τ T r with
      | none => simp [h1, h2] at h
      | some as' =>
        cases h3 : evalVal τ f t with
        | none => simp [h3] at hv
        | some v =>
          cases h4 : evalVals τ f r with
          | none => simp [h3, h4] at hv
          | some vs' =>
            rw [h1, h2] at h
            rw [val_ty hT t a v h1 h3, vals_ty hT r as' vs' h2 h4]
            exact h
end

end Types

end Kernel.ObligationProblem
