module

public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept

/-!
# A write in the store and the same walk in a version

Below a parameter the version of a root and the store can hold different values, and
the tags above a written place are known of the store alone. Where one path reaches one
part in both values, its steps are the same in both, so a write of a part that steps
lead to in the store leaves the path its place in the version too [REF-2, OP-11].
-/

@[expose] public section

namespace Kernel.DescribeProof.ReferencesSelect

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-- A part an observation reaches in two values is reached in the first by a step
that the tag of the second allows. -/
theorem part_beside {a x : Owned} {ty el el' : σ.Ty} {o : ObservationStep} {t t' : Path}
    (h : ObservationStep.part σ a ty o = some (t, el)) (h' : ObservationStep.part σ x ty o = some (t', el')) :
    TypeStep σ (tagsIn x []) ty t el := by
  cases o with
  | field f =>
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases eq
    exact .field f e.1 e.2 he
  | payload vn f =>
    have step := typeStep_of_part h'
    have same : t = t' ∧ el = el' := by
      simp only [ObservationStep.part] at h h'
      cases hv : σ.variants ty with
      | none => rw [hv] at h; cases h
      | some vs =>
        cases hf : σ.payloadField ty vn f with
        | none => rw [hv, hf] at h; cases h
        | some e =>
          rw [hv, hf] at h h'
          dsimp only at h h'
          split at h
          · split at h'
            · cases h
              cases h'
              exact ⟨rfl, rfl⟩
            · cases h'
          · cases h
    rw [same.1, same.2]
    exact step
  | index z =>
    simp only [ObservationStep.part] at h
    split at h
    · next el' k he _ =>
      cases h
      exact .slot k _ he
    · cases h
  | _ => simp [ObservationStep.part] at h

/-- `clear_of_leads` with the steps to the written part known in another value, in
which the walk reaches the same part. -/
theorem clear_beside (laws : StateLaws σ) {idx : String → Option Int} : ∀ (p : SPath) (a x : Owned)
    (ty tq tp tp' : σ.Ty) (q r : Path), TypeLeads σ (tagsIn x) ty q tq → walkPath σ idx a ty p = some (r, tp) →
      walkPath σ idx x ty p = some (r, tp') → (q <+: r → q = r) → Clear σ idx a ty p q
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => True.intro
  | s :: p, a, x, ty, tq, tp, tp', q, r, way, hp, hx, hn => by
    obtain ⟨o, t, el, ho, hpart, hr⟩ := walk_uncons hp
    obtain ⟨o', t', el', ho', hpart', hr'⟩ := walk_uncons hx
    obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
    have step : TypeStep σ (tagsIn x []) ty t el := part_beside hpart hpart'
    obtain ⟨v, hv⟩ : ∃ v, r = t ++ v := by
      rcases hr with ⟨_, v, _, _, h⟩ | ⟨_, h, _⟩
      · exact ⟨v, h⟩
      · exact ⟨[], by rw [h, List.append_nil]⟩
    obtain ⟨v', hv'⟩ : ∃ v, r = t' ++ v := by
      rcases hr' with ⟨_, v, _, _, h⟩ | ⟨_, h, _⟩
      · exact ⟨v, h⟩
      · exact ⟨[], by rw [h, List.append_nil]⟩
    obtain ⟨et, el_⟩ : t = t' ∧ el = el' := by
      rcases typeStep_apart laws step (typeStep_of_part hpart') with same | apart
      · exact same
      · exact absurd (Eq.subst (motive := fun z => t ++ v <+: z) (hv.symm.trans hv') (List.prefix_refl _))
          (apart_heads apart)
    rw [← et, ← el_] at hr'
    cases way with
    | nil =>
      have e := hn List.nil_prefix
      rw [hv] at e
      exact absurd (List.append_eq_nil_iff.1 e.symm).1 (part_ne_nil hpart)
    | cons t2 u _ _ step' rest =>
      refine ⟨o, t, el, ho, hpart, fun z hz w hw => ?_, ?_⟩
      · subst hz
        exact apart_below u (typeStep_word laws step' (part_element hpart) hw)
      rcases typeStep_apart laws step step' with ⟨rfl, rfl⟩ | apart
      · refine .inr ⟨u, rfl, fun hnil => ?_, fun c hc => ?_⟩
        · subst hnil
          rw [List.append_nil] at hn
          have he := hn (by rw [hv]; exact List.prefix_append t v)
          have nil : v = [] := by
            rw [hv] at he
            simpa using he.symm
          subst nil
          rcases hr with ⟨c, w, _, hwalk, h⟩ | ⟨h, _, _⟩
          · obtain rfl : w = [] := by simpa using h.symm.trans hv
            by_cases hpe : p = []
            · exact hpe
            · exact (walk_ne_nil hpe hwalk rfl).elim
          · exact h
        · rcases hr with ⟨c', w, hc', hwalk, h⟩ | ⟨h, _, _⟩
          · obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
            rcases hr' with ⟨d, w', hd, hwalk', h'⟩ | ⟨h', _, _⟩
            · obtain rfl : w = w' := List.append_cancel_left (h.symm.trans h')
              refine clear_beside laws p c d el tq tp tp' u w (by rw [← tagsIn_below hd]; exact rest) hwalk hwalk'
                fun hpre => ?_
              have he := hn (by rw [h]; exact (List.prefix_append_right_inj t).2 hpre)
              rw [h] at he
              exact List.append_cancel_left he
            · subst h'
              exact True.intro
          · subst h
            exact True.intro
      · exact .inl (apart_symm (apart_below u (apart_symm apart)))

end Kernel.DescribeProof.ReferencesSelect
