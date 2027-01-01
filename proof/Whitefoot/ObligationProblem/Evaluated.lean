module

public import Whitefoot.ObligationProblem.Translate
public import Whitefoot.RelSubstitution

/-!
# The names a term evaluates

A term with a value has a value for each name it evaluates (`evaluated`), so a
name such a term reads is bound to an owned value (`val_has`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

/-! ## Names a term with a value evaluates -/

section Has

variable {τ : RelSetting} {f : RelFrame τ}

theorem read_of_value {x : Option (ReadSoFar τ)} {v : Val} (h : relValueOf x = some v) : ∃ r, x = some r := by
  cases x with
  | none => cases h
  | some r => exact ⟨r, rfl⟩

theorem read_of_measure {x : Option (ReadSoFar τ)} {m : String} {v : Val} (h : relMeasureOf τ m x = some v) :
    ∃ r, x = some r := by
  cases x with
  | none => cases h
  | some r => exact ⟨r, rfl⟩

theorem int_of_some {x : Option Val} {z : Int} (h : x.bind Val.asInt = some z) : ∃ v, x = some v := by
  obtain ⟨v, h1, _⟩ := rel_bind_some h
  exact ⟨v, h1⟩

/-- A name that is no constant and no bound variable is bound to an owned
value. -/
def Has (f : RelFrame τ) (x : String) : Prop :=
  τ.constant x = none → f.bound.lookup x = none → ∃ e w, f.lookup x = some e ∧ e.held = .owned w

/-- A cursor at a root's content is at an owned value. -/
def AtOwned (c : Cursor) : Prop := ∀ rt h, c = .held rt h → ∃ w, h = .owned w

theorem atOwned_part {c c' : Cursor} {i : Nat} {pre : Path} (h : c.part i pre = some c') : AtOwned c := by
  intro rt hd he
  subst he
  cases hd with
  | owned w => exact ⟨w, rfl⟩
  | ref _ _ => cases h
  | range _ _ _ => cases h

theorem atOwned_value {c : Cursor} {w : Owned} (h : c.value? = some w) : AtOwned c := by
  intro rt hd he
  subst he
  cases hd with
  | owned w => exact ⟨w, rfl⟩
  | ref _ _ => cases h
  | range _ _ _ => cases h

theorem atOwned_field {r r' : ReadSoFar τ} {fl : String} (h : stepField τ fl r = some r') : AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  simp only [stepField] at h
  split at h
  · obtain ⟨c', h1, _⟩ := rel_map_some h
    exact atOwned_part h1
  · cases h

theorem atOwned_payload {r r' : ReadSoFar τ} {vn fl : String} (h : stepPayload τ vn fl r = some r') :
    AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  simp only [stepPayload] at h
  split at h
  · split at h
    · split at h
      · obtain ⟨c', h1, _⟩ := rel_map_some h
        exact atOwned_part h1
      · cases h
    · cases h
  · cases h

theorem atOwned_index {r r' : ReadSoFar τ} {z : Int} (h : stepIndex τ z r = some r') : AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  by_cases hc : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hc
    intro rt h1 he
    cases he
  · rw [RelSubst.stepIndex_plain z c ty e (fun s hd he => hc ⟨s, hd, he⟩)] at h
    simp only [RelSubst.plainIndex] at h
    split at h
    · split at h
      · obtain ⟨c', h1, _⟩ := rel_map_some h
        exact atOwned_part h1
      · cases h
    · cases h

theorem atOwned_measure {r : ReadSoFar τ} {m : String} {v : Val} (h : relMeasureOf τ m (some r) = some v) :
    AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  obtain ⟨z, h1, _⟩ := rel_map_some (show (c.measure τ ty m).map Val.int = some v from h)
  intro rt hd he
  subst he
  obtain ⟨w, h2, _⟩ := rel_bind_some (show ((Cursor.held rt hd).value?.bind (τ.measure ty m)) = some z from h1)
  exact atOwned_value h2 rt hd rfl

mutual
theorem read_has : ∀ (t : Term) (r : ReadSoFar τ), readAt τ f false t = some r → AtOwned r.1 →
    ∀ x ∈ evaluated t, Has f x
  | .name y, r, h, hp, x, hx => by
    rw [List.mem_singleton.1 hx]
    intro hc hb
    simp only [readAt, hb] at h
    cases hl : f.lookup y with
    | none =>
      simp only [hl, constRead, hc] at h
      cases h
    | some e =>
      simp only [hl] at h
      cases h
      obtain ⟨w, hw⟩ := hp _ _ rfl
      exact ⟨e, w, rfl, hw⟩
  | .field t fl, r, h, _, x, hx => by
    rw [rel_readAt_field] at h
    obtain ⟨r', h1, h2⟩ := rel_bind_some h
    exact read_has t r' h1 (atOwned_field h2) x hx
  | .payload t vn fl, r, h, _, x, hx => by
    rw [rel_readAt_payload] at h
    obtain ⟨r', h1, h2⟩ := rel_bind_some h
    exact read_has t r' h1 (atOwned_payload h2) x hx
  | .index t i, r, h, _, x, hx => by
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at h; cases h
    | some z =>
      rw [rel_readAt_index_some τ f hz] at h
      obtain ⟨r', h1, h2⟩ := rel_bind_some h
      obtain ⟨v, hv⟩ := int_of_some hz
      rcases List.mem_append.1 hx with hx | hx
      · exact read_has t r' h1 (atOwned_index h2) x hx
      · exact val_has i v hv x hx
  | .entry _, _, _, _, _, hx => by cases hx
  | .deref _, _, _, _, _, hx => by cases hx
  | .lit .., _, _, _, _, hx => by cases hx
  | .flt .., _, _, _, _, hx => by cases hx
  | .measure .., _, h, _, _, _ => by rw [rel_readAt_measure] at h; cases h
  | .row .., _, h, _, _, _ => by rw [rel_readAt_row] at h; cases h
  | .add .., _, h, _, _, _ => by rw [rel_readAt_add] at h; cases h
  | .sub .., _, h, _, _, _ => by rw [rel_readAt_sub] at h; cases h
  | .mul .., _, h, _, _, _ => by rw [rel_readAt_mul] at h; cases h

/-- Each name a term with a value evaluates is bound to a value. -/
theorem val_has : ∀ (t : Term) (v : Val), evalVal τ f t = some v → ∀ x ∈ evaluated t, Has f x
  | .name y, v, h, x, hx => by
    rw [List.mem_singleton.1 hx]
    intro hc hb
    simp only [evalVal, hb] at h
    cases hl : f.lookup y with
    | none =>
      simp only [hl, constRead, hc] at h
      cases h
    | some e =>
      simp only [hl] at h
      cases hh : e.held with
      | owned w => exact ⟨e, w, rfl, hh⟩
      | ref _ _ => rw [hh] at h; cases h
      | range _ _ _ => rw [hh] at h; cases h
  | .field t fl, v, h, x, hx => by
    rw [rel_evalVal_field, rel_readAt_field] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, h2⟩ := rel_bind_some hr
    exact read_has t r' h1 (atOwned_field h2) x hx
  | .payload t vn fl, v, h, x, hx => by
    rw [rel_evalVal_payload, rel_readAt_payload] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, h2⟩ := rel_bind_some hr
    exact read_has t r' h1 (atOwned_payload h2) x hx
  | .index t i, v, h, x, hx => by
    rw [rel_evalVal_index] at h
    obtain ⟨r, hr⟩ := read_of_value h
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at hr; cases hr
    | some z =>
      rw [rel_readAt_index_some τ f hz] at hr
      obtain ⟨r', h1, h2⟩ := rel_bind_some hr
      obtain ⟨v', hv⟩ := int_of_some hz
      rcases List.mem_append.1 hx with hx | hx
      · exact read_has t r' h1 (atOwned_index h2) x hx
      · exact val_has i v' hv x hx
  | .measure t m, v, h, x, hx => by
    rw [rel_evalVal_measure] at h
    obtain ⟨r, hr⟩ := read_of_measure h
    rw [hr] at h
    exact read_has t r hr (atOwned_measure h) x hx
  | .row r tys args, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next hvs => exact vals_has args _ hvs x hx
    · cases h
  | .add a b, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨y, hy⟩ := int_of_some h1
      obtain ⟨z, hz⟩ := int_of_some h2
      exact (List.mem_append.1 hx).elim (val_has a y hy x) (val_has b z hz x)
    · cases h
  | .sub a b, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨y, hy⟩ := int_of_some h1
      obtain ⟨z, hz⟩ := int_of_some h2
      exact (List.mem_append.1 hx).elim (val_has a y hy x) (val_has b z hz x)
    · cases h
  | .mul a b, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨y, hy⟩ := int_of_some h1
      obtain ⟨z, hz⟩ := int_of_some h2
      exact (List.mem_append.1 hx).elim (val_has a y hy x) (val_has b z hz x)
    · cases h
  | .lit .., _, _, _, hx => by cases hx
  | .flt .., _, _, _, hx => by cases hx
  | .entry _, _, _, _, hx => by cases hx
  | .deref _, _, _, _, hx => by cases hx

theorem vals_has : ∀ (ts : Terms) (vs : List Val), evalVals τ f ts = some vs → ∀ x ∈ evaluatedEach ts, Has f x
  | .nil, _, _, _, hx => by cases hx
  | .cons t r, vs, h, x, hx => by
    simp only [evalVals] at h
    split at h
    · next h1 h2 => exact (List.mem_append.1 hx).elim (val_has t _ h1 x) (vals_has r _ h2 x)
    · cases h
end

end Has

end Kernel.ObligationProblem
