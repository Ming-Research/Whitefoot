module

public import Whitefoot.StateProof.ReadMap.Counts

/-!
# A rewrite over values keeps a clause's meaning (`ReadMapMeans`)

A clause a read map rewrites (`MapSource`) has one form (`ReadMap/Source.lean`), and its terms
mean what their normal forms mean (`ReadMap/Norm.lean`). A read in this form is followed step by
step beside its rewrite (`ReadMap/Steps.lean`, `ReadMap/Read.lean`), and the relations and the
range clauses follow (`ReadMap/Clause.lean`). A contract's clause has its captured counts read
from the arguments first (`ReadMap/Counts.lean`).
-/

@[expose] public section


namespace Kernel
namespace ReadMapProof

open RelSubst

/-- A successful rewrite is the clause's, and selects no referent. -/
theorem checkedValues_stable {σ : StateSetting} {m : ReadMap} {s body : Stated} {avoid : List String}
    (h : s.checkedValues σ m avoid = some body) : s.toValues m avoid = body ∧ body.stable = true := by
  unfold Stated.checkedValues at h
  obtain ⟨_, -, h⟩ := rel_bind_some h
  obtain ⟨_, -, h⟩ := rel_bind_some h
  obtain ⟨_, h1, h2⟩ := rel_bind_some h
  have hb : s.toValues m avoid = body := Option.some.inj h2
  refine ⟨hb, ?_⟩
  by_cases hp : ((s.toValues m avoid).stable && (s.toValues m avoid).scoped) = true
  · rw [Bool.and_eq_true] at hp
    rw [← hb]
    exact hp.1
  · exfalso
    have h3 : (if ((s.toValues m avoid).stable && (s.toValues m avoid).scoped) = true then
        pure () else failure : Option Unit) = some _ := h1
    rw [ite_eq_right hp] at h3
    cases h3

theorem shaped_source {σ : StateSetting} (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind}
    {s : Stated} (h : MapSource σ.toRelSetting ctx k s) : StatedShaped s := by
  rcases h with h | ⟨-, e, result, ty, -, h, rfl⟩ | ⟨binder, ty, clause, value, h, hv, rfl⟩
  · exact shaped_of_formed hL h
  · exact shaped_atResult hL result h
  · rcases hv with ⟨x, hx, -⟩ | ⟨x, _, hx, -⟩
    · exact shaped_invariant hL h binder x (Or.inl hx)
    · exact shaped_invariant hL h binder x (Or.inr hx)

/-- A clause of the form and its checked rewrite hold alike in frames that
agree at its read uses, whatever its source. -/
theorem means_shaped {σ : StateSetting} (hL : StateLaws σ) {m : ReadMap} {s body : Stated} {avoid : List String}
    {f g : RelFrame σ.toRelSetting} (hs : StatedShaped s) (hc : s.checkedValues σ m avoid = some body)
    (hag : ReadMapAgrees σ m s f g) : Holds σ.toRelSetting f s ↔ Holds σ.toRelSetting g body := by
  obtain ⟨rfl, hst⟩ := checkedValues_stable hc
  obtain ⟨hf, hg, hu⟩ := hag
  cases s with
  | rel r => exact means_single hL hf hg hs hst hu
  | range c =>
    rw [toValues_range] at hst ⊢
    exact means_range hL hf hg hs hst (fun u h =>
      ⟨hu u h, fun y hy => List.mem_append.2 (Or.inr (List.mem_filterMap.2 ⟨u, h, hy⟩))⟩)

end ReadMapProof

theorem readMapMeans : ReadMapMeans :=
  fun _ _ _ _ _ _ _ _ _ hL hsrc hc hag => ReadMapProof.means_shaped hL (ReadMapProof.shaped_source hL hsrc) hc hag

end Kernel
