import Whitefoot.DescribeProof.ReferencesSelect.Leads
import Whitefoot.StateProof.CallWrites.Mixed

/-!
# Replacing several typed parts of one value [TYPE-12]

A return may change several disjoint parts of a caller's value.
Take them from the final value one by one. The intermediate values
have the original tags on the way to each remaining part.
-/

namespace Kernel.WaysKept

open StateProof StateProof.CallWrites DescribeProof.ReferencesSelect

variable {σ : StateSetting} {a b : Owned} {ty : σ.Ty}

/-- Each replacement has an occupied source and a typed destination.
The aggregate shapes above it agree in the two values. -/
structure Replacement (σ : StateSetting) (a b : Owned) (ty : σ.Ty) (q : Path) : Prop where
  takes : Takes a b q
  present : (a.at? q).isSome = true
  typed : ∃ el v, TypeLeads σ (tagsIn a) ty q el ∧ b.at? q = some v ∧ σ.typed v el = true

private theorem shape_tags (a : Owned) (q : Path) :
    tagsIn a q = (shapeAt (some a) q).join.map (fun x => x.2.1) := by
  rw [shapeAt_some]
  unfold tagsIn
  cases a.at? q with
  | none => rfl
  | some v => cases v <;> rfl

private theorem replacements_mixed (laws : StateLaws σ) (typed : σ.typed a ty = true)
    (qs : List Path) (apart : qs.Pairwise fun p q => ¬ p <+: q ∧ ¬ q <+: p)
    (good : ∀ q ∈ qs, Replacement σ a b ty q) :
    ∃ m, Mixed (fun q => q ∈ qs) a b m ∧ σ.typed m ty = true := by
  induction qs with
  | nil => exact ⟨a, (Mixed.start a b).congr (by simp), typed⟩
  | cons q qs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨m, mixed, fits⟩ := ih rest fun y hy => good y (List.mem_cons_of_mem _ hy)
    obtain ⟨takes, present, el, v, steps, value, valid⟩ := good q List.mem_cons_self
    refine ⟨takeShared b m q, (take_mixed mixed q).congr (by simp [or_comm]), ?_⟩
    cases q with
    | nil =>
      have eq : takeShared b m [] = b := by
        unfold takeShared
        rw [(Takes.whole m b).alike]
        rfl
      rw [eq]
      rw [Writes.at_nil] at value
      cases value
      exact (leads_first steps).elim (fun h => h.2.symm ▸ valid) (by
        rintro ⟨t, u, mid, eq, step, _⟩
        exact absurd (List.append_eq_nil_iff.mp eq.symm).1 (typeStep_ne_nil step))
    | cons i r =>
      rcases takeShared_cases b m i r with ⟨same, _⟩ | ⟨m', eq, put, _⟩
      · rw [same]
        exact fits
      rw [eq]
      rw [value] at put
      have old := mixed.beside (i :: r) fun y hy => (first y hy).symm
      refine laws.part_replaced m v m' ty el (i :: r) fits (leads_congr steps ?_) (by rw [old]; exact present) valid put
      intro d pre _
      rw [shape_tags, shape_tags a, mixed.above d]
      exact fun y hy sub => (first y hy).2 (sub.trans pre)

/-- Beside the replacements the final value agrees with the old one.
Above them its shape suffices, including the number of vacant parts. -/
theorem replacements_typed (laws : StateLaws σ) (typed : σ.typed a ty = true)
    (qs : List Path) (apart : qs.Pairwise fun p q => ¬ p <+: q ∧ ¬ q <+: p)
    (good : ∀ q ∈ qs, Replacement σ a b ty q)
    (same : ∀ x : Path, (∀ q ∈ qs, ¬ q <+: x ∧ ¬ x <+: q) → a.at? x = b.at? x) :
    σ.typed b ty = true := by
  obtain ⟨m, mixed, fits⟩ := replacements_mixed laws typed qs apart good
  suffices m = b by rwa [← this]
  refine value_ext m.size m b (Nat.le_refl _) fun x => ?_
  by_cases under : ∃ q ∈ qs, q <+: x
  · obtain ⟨q, mem, pre⟩ := under
    exact .inl (mixed.under q x mem (good q mem).takes pre)
  have off : ∀ q ∈ qs, ¬ q <+: x := fun q mem pre => under ⟨q, mem, pre⟩
  by_cases above : ∃ q ∈ qs, x <+: q
  · obtain ⟨q, mem, pre⟩ := above
    right
    rw [mixed.above x off]
    exact (good q mem).takes.above x pre (fun eq => off q mem (by rw [eq]; exact List.prefix_refl _))
  have away : ∀ q ∈ qs, ¬ q <+: x ∧ ¬ x <+: q := fun q mem =>
    ⟨off q mem, fun pre => above ⟨q, mem, pre⟩⟩
  exact .inl ((mixed.beside x away).trans (same x away))

end Kernel.WaysKept
