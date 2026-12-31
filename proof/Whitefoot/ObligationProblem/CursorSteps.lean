module

public import Whitefoot.StateProof.Basics
public import Whitefoot.RelReads

/-!
# Steps of a plain value read shared by contract mapping and term translation
-/

@[expose] public section


namespace Kernel.ObligationProblem

variable {σ : StateSetting}

/-! ## Parts of a value that a cursor reads -/

/-- A cursor of a read that takes no referent: what a root holds, or a part of
a value. -/
def Plain (c : Cursor) : Prop := (∃ r h, c = .held r h) ∨ ∃ w, c = .value w

theorem part_plain {c c' : Cursor} (hc : Plain c) {i : Nat} {pre : Path} (h : c.part i pre = some c') :
    ∃ w w', c.value? = some w ∧ c' = .value w' ∧ w.at? (pre ++ [i]) = some w' := by
  rcases hc with ⟨r, hd, rfl⟩ | ⟨w, rfl⟩
  · cases hd with
    | owned w =>
      obtain ⟨w', h1, h2⟩ := rel_map_some (show (w.at? (pre ++ [i])).map Cursor.value = some c' from h)
      exact ⟨w, w', rfl, h2.symm, h1⟩
    | ref _ _ => cases h
    | range _ _ _ => cases h
  · obtain ⟨w', h1, h2⟩ := rel_map_some (show (w.at? (pre ++ [i])).map Cursor.value = some c' from h)
    exact ⟨w, w', rfl, h2.symm, h1⟩

theorem part_back {c : Cursor} (hc : Plain c) {w w' : Owned} {i : Nat} {pre : Path} (hv : c.value? = some w)
    (h : w.at? (pre ++ [i]) = some w') : c.part i pre = some (.value w') := by
  rcases hc with ⟨r, hd, rfl⟩ | ⟨u, rfl⟩
  · cases hd with
    | owned u =>
      cases (show some u = some w from hv)
      show (w.at? (pre ++ [i])).map Cursor.value = _
      rw [h]
      rfl
    | ref _ _ => cases hv
    | range _ _ _ => cases hv
  · cases (show some u = some w from hv)
    show (w.at? (pre ++ [i])).map Cursor.value = _
    rw [h]
    rfl

/-- One step of a read, by what it selects. -/
def stepObs (σ : RelSetting) : ObservationStep → ReadSoFar σ → Option (ReadSoFar σ)
  | .field f => stepField σ f
  | .payload v f => stepPayload σ v f
  | .index z => stepIndex σ z
  | _ => fun _ => none

theorem step_some {o : ObservationStep} {c c' : Cursor} {ty el : σ.Ty} {e e' : Bool} (hc : Plain c)
    (h : stepObs σ.toRelSetting o (c, ty, e) = some (c', el, e')) :
    ∃ w w' pt, c.value? = some w ∧ c' = .value w' ∧ o.part σ w ty = some (pt, el) ∧ w.at? pt = some w' := by
  cases o with
  | field f =>
    simp only [stepObs, stepField] at h
    cases hf : σ.field ty f with
    | none => simp [hf] at h
    | some p =>
      obtain ⟨i, t⟩ := p
      rw [hf] at h
      obtain ⟨c1, h1, h2⟩ := rel_map_some h
      cases h2
      obtain ⟨w, w', a1, a2, a3⟩ := part_plain hc h1
      exact ⟨w, w', [i], a1, a2, by simp [ObservationStep.part, hf], a3⟩
  | payload v f =>
    simp only [stepObs, stepPayload] at h
    cases h1 : σ.variants ty with
    | none => simp [h1] at h
    | some vs =>
      cases h2 : c.value? with
      | none => simp [h1, h2] at h
      | some w =>
        cases h3 : indexIn v vs with
        | none => simp [h1, h2, h3] at h
        | some n =>
          cases h4 : w.tag? with
          | none => simp [h1, h2, h3, h4] at h
          | some tag =>
            cases h5 : σ.payloadField ty v f with
            | none => simp [h1, h2, h3, h4, h5] at h
            | some p =>
              obtain ⟨i, t⟩ := p
              simp only [h1, h2, h3, h4, h5] at h
              split at h
              · next ht =>
                obtain ⟨c1, h6, h7⟩ := rel_map_some h
                cases h7
                obtain ⟨u, w', a1, a2, a3⟩ := part_plain hc h6
                rw [h2] at a1
                cases a1
                have ht' : tag = n := by simpa using ht
                exact ⟨w, w', [i], rfl, a2, by simp [ObservationStep.part, h1, h3, h4, h5, ht'], a3⟩
              · cases h
  | index z =>
    have hth : ∀ s hd, c ≠ .through s hd := by
      rcases hc with ⟨r, hd, rfl⟩ | ⟨w, rfl⟩ <;> intro s hd' he <;> cases he
    have h' : RelSubst.plainIndex σ.toRelSetting z (c, ty, e) = some (c', el, e') := by
      rw [← RelSubst.stepIndex_plain z c ty e hth]
      exact h
    simp only [RelSubst.plainIndex] at h'
    cases h1 : σ.element ty with
    | none => simp [h1] at h'
    | some t =>
      cases h2 : c.value? with
      | none => simp [h1, h2] at h'
      | some w =>
        cases h3 : σ.slot ty w z with
        | none => simp [h1, h2, h3] at h'
        | some k =>
          simp only [h1, h2, h3] at h'
          obtain ⟨c1, h6, h7⟩ := rel_map_some h'
          cases h7
          obtain ⟨u, w', a1, a2, a3⟩ := part_plain hc h6
          rw [h2] at a1
          cases a1
          exact ⟨w, w', σ.toRelSetting.slotPath ty k, rfl, a2, by simp [ObservationStep.part, h1, h3], a3⟩
  | _ => cases h

theorem step_back {o : ObservationStep} {c : Cursor} {w w' : Owned} {ty el : σ.Ty} {pt : Path} (e : Bool)
    (hc : Plain c) (hv : c.value? = some w) (hp : o.part σ w ty = some (pt, el)) (ha : w.at? pt = some w') :
    stepObs σ.toRelSetting o (c, ty, e) = some (.value w', el, e) := by
  cases o with
  | field f =>
    simp only [ObservationStep.part] at hp
    obtain ⟨⟨i, t⟩, h1, h2⟩ := rel_map_some hp
    cases h2
    simp only [stepObs, stepField, h1]
    rw [part_back (pre := []) hc hv ha]
    rfl
  | payload v f =>
    simp only [ObservationStep.part] at hp
    cases h1 : σ.variants ty with
    | none => simp [h1] at hp
    | some vs =>
      cases h5 : σ.payloadField ty v f with
      | none => simp [h1, h5] at hp
      | some p =>
        obtain ⟨i, t⟩ := p
        simp only [h1, h5] at hp
        split at hp
        · next ht =>
          cases hp
          rw [Bool.and_eq_true] at ht
          obtain ⟨tag, h4⟩ := Option.isSome_iff_exists.1 ht.1
          have h3 : indexIn v vs = some tag := by
            have := beq_iff_eq.1 ht.2
            rw [this, h4]
          simp only [stepObs, stepPayload, h1, hv, h3, h4, h5, beq_self_eq_true, ↓reduceIte]
          rw [part_back (pre := []) hc hv ha]
          rfl
        · cases hp
  | index z =>
    have hth : ∀ s hd, c ≠ .through s hd := by
      rcases hc with ⟨r, hd, rfl⟩ | ⟨w, rfl⟩ <;> intro s hd' he <;> cases he
    show stepIndex σ.toRelSetting z (c, ty, e) = _
    rw [RelSubst.stepIndex_plain z c ty e hth]
    simp only [ObservationStep.part] at hp
    cases h1 : σ.element ty with
    | none => simp [h1] at hp
    | some t =>
      cases h3 : σ.slot ty w z with
      | none => simp [h1, h3] at hp
      | some k =>
        simp only [h1, h3, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp only [RelSubst.plainIndex, h1, hv, h3]
        rw [part_back hc hv ha]
        rfl
  | _ => cases hp

end Kernel.ObligationProblem
