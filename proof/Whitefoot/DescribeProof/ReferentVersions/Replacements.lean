import Whitefoot.DescribeProof.ReferencesSelect.Leads
import Whitefoot.DescribeProof.ReferentVersions.Writes
import Whitefoot.StateProof.Header.Overlaid

/-!
# Complete values at call and loop cuts (#2199, #2240)

The physical edits can be smaller than a typed part. In particular a
window can acquire an element and a length in separate edits. Compare
the completed window with the input before replacing it in its parent.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {ty : σ.Ty} {old input final : Owned}

/-- At a call, only untouched paths *inside* the cut must agree with
the input. The layout test applies to outermost writes only. -/
theorem mixed_at_cut {Q : Path → Prop} (mix : Mixed Q old input final)
    (layout : ∀ q, Q q → Due Q old input q) (cut : Path)
    (spared : ∀ p, cut <+: p → (∀ q, Q q → ¬ q <+: p ∧ ¬ p <+: q) →
      old.at? p = input.at? p) : final.at? cut = input.at? cut := by
  apply content_ext
  intro r
  simp only [shapeAt, ← rel_at?_append]
  let p := cut ++ r
  by_cases under : ∃ q, Q q ∧ q <+: p
  · obtain ⟨q, named, le⟩ := under
    obtain ⟨outer, written, above, fits⟩ := taken_at layout named
    exact .inl (mix.under outer p written fits (above.trans le))
  have clear : ∀ q, Q q → ¬ q <+: p := fun q h le => under ⟨q, h, le⟩
  by_cases over : ∃ q, Q q ∧ p <+: q
  · obtain ⟨q, named, le⟩ := over
    obtain ⟨same, agg⟩ := shape_over layout named le clear
    have shape := mix.above p clear
    rw [← shape] at agg
    exact .inr ⟨shape.trans same, agg⟩
  have off : ∀ q, Q q → ¬ q <+: p ∧ ¬ p <+: q :=
    fun q h => ⟨clear q h, fun le => over ⟨q, h, le⟩⟩
  exact .inl ((mix.beside p off).trans (spared p (List.prefix_append _ _) off))

/-- At the cut itself, the actual change and the overlay both respect
the header's list. A named child can be newly occupied. Compare the
lengths before invoking the selection test on such a child. -/
theorem overlay_at_cut {N R : PlaceSet} (change : DiffersAt N R old input)
    (laid : DiffersAt N R old final) (takes : TakesAt N final input)
    (room : Roomy R final input) (mix : Mix old input final) : final = input := by
  induction change generalizing final with
  | named here => simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
  | same => exact mix.self rfl
  | @parts N R hp t os xs growth one kids ih =>
    rcases laid.from_agg with here | ⟨rs, rfl, _, other, sub⟩
    · simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
    have even : rs.length = xs.length := by
      rcases mix.header with ⟨_, eq⟩ | ⟨_, eq⟩
      · simp only [Owned.partCount] at eq
        rcases growth with same | ⟨grows, le⟩
        · omega
        · have := room [] hp t rs xs grows (.nil _) (by simp [Owned.at?]) (by simp [Owned.at?])
          omega
      · exact eq.symm
    congr 1
    refine parts_ext rs xs even fun i => ?_
    by_cases named : N [(some t, i)]
    · by_cases lt : i < rs.length
      · have eq := takes [i] (by rw [tagsTo_agg]; exact named) (.one lt) (.one _ i)
        rw [at_part, at_part] at eq
        exact eq
      · have absent : ∀ ps : Parts, ps.length ≤ i → ps.get? i = none := by
          intro ps le
          cases h : ps.get? i with
          | none => rfl
          | some v => exact absurd (get?_lt ps i v h) (Nat.not_lt_of_ge le)
        rw [absent rs (by omega), absent xs (by omega)]
    cases ho : (os.get? i).join with
    | none => exact ((other i named).1 ho).trans ((one i named).1 ho).symm
    | some o =>
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
        (show (xs.get? i).join ≠ none from fun h => by rw [(one i named).2 h] at ho; cases ho)
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
        (show (rs.get? i).join ≠ none from fun h => by rw [(other i named).2 h] at ho; cases ho)
      rw [hz, hx]
      apply congrArg some
      have atX : (Owned.agg hp t xs).at? [i] = some x := by rwa [at_part]
      refine ih i o x ho hx (sub i o z ho hz) (takes.child hz atX) (room.child hz atX) ?_
      have step := mix.step i
      rw [at_part, at_part, at_part, ho, hx, hz] at step
      rcases step with eq | eq | ⟨_, _, _, a, b, c, m⟩
      · cases eq
        exact .left _ _
      · cases eq
        exact .right _ _
      · cases a
        cases b
        cases c
        exact m

private theorem fits_beside {Q : Path → Prop} {w y : Owned} {q : Path}
    (mix : Mixed Q old input w) (off : ∀ p, Q p → ¬ p <+: q ∧ ¬ q <+: p)
    (fits : FitsPart σ ty old q y) : FitsPart σ ty w q y := by
  cases q with
  | nil => exact fits
  | cons i tail =>
    obtain ⟨t, leads, present, typed⟩ := fits
    refine ⟨t, DescribeProof.ReferencesSelect.leads_congr leads ?_, ?_, typed⟩
    · intro d le _
      have eq := mix.above d fun p h below => (off p h).1 (below.trans le)
      rw [shapeAt_some, shapeAt_some] at eq
      unfold tagsIn
      cases a : w.at? d <;> cases b : old.at? d <;> rw [a, b] at eq
      · cases eq
      · cases eq
      · exact (shape_parts (Option.some.inj eq)).1
    · rwa [mix.beside _ off]

private theorem rebuild (laws : StateLaws σ) (cuts : List Path)
    (disjoint : cuts.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p))
    (parts : ∀ q ∈ cuts, ∃ y, input.at? q = some y ∧ FitsPart σ ty old q y)
    {Q : Path → Prop} {w : Owned} (mix : Mixed Q old input w)
    (off : ∀ q ∈ cuts, ∀ p, Q p → ¬ p <+: q ∧ ¬ q <+: p)
    (typed : σ.typed w ty = true) :
    ∃ z, Mixed (fun p => Q p ∨ p ∈ cuts) old input z ∧ σ.typed z ty = true := by
  induction cuts generalizing Q w with
  | nil => exact ⟨w, mix.congr (by simp), typed⟩
  | cons q qs ih =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.1 disjoint
    obtain ⟨y, found, fits⟩ := parts q List.mem_cons_self
    have here := fits_beside mix (off q List.mem_cons_self) fits
    have next : σ.typed (takeShared input w q) ty = true := by
      cases q with
      | nil =>
        rw [Writes.at_nil] at found
        cases found
        exact (show σ.typed input ty = true from here)
      | cons i rest =>
        rcases takeShared_cases input w i rest with ⟨same, _⟩ | ⟨z, eq, put, _⟩
        · rwa [same]
        · rw [found] at put
          rw [eq]
          exact here.replaced laws typed put
    obtain ⟨z, combined, result⟩ := ih tail (fun p h => parts p (List.mem_cons_of_mem _ h))
      (take_mixed mix q) (fun r h p hp => by
        rcases hp with prev | rfl
        · exact off r (List.mem_cons_of_mem _ h) p prev
        · exact apart r h) next
    exact ⟨z, combined.congr (by simp [or_assoc]), result⟩

/-- Reconstruct the final root at its outer typed cuts. Layout is
required above the cuts only. A replaced window may change its length,
start and occupancy together, including a previously vacant slot. -/
theorem replacements_typed (laws : StateLaws σ) (before : σ.typed old ty = true)
    (cuts : List Path) (disjoint : cuts.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p))
    (layout : ∀ q ∈ cuts, CallWrites.Takes old final q)
    (parts : ∀ q ∈ cuts, ∃ y, final.at? q = some y ∧ FitsPart σ ty old q y)
    (spared : ∀ p, (∀ q ∈ cuts, ¬ q <+: p ∧ ¬ p <+: q) → old.at? p = final.at? p) :
    σ.typed final ty = true := by
  obtain ⟨z, mixed, typed⟩ := rebuild laws cuts disjoint parts (Mixed.start old final)
    (fun _ _ _ impossible => impossible.elim) before
  have eq := mixed_at_cut (mixed.congr (Q' := fun p => p ∈ cuts) (by simp))
    (fun q h _ => layout q h) [] (fun p _ => spared p)
  rw [Writes.at_nil, Writes.at_nil] at eq
  exact Option.some.inj eq ▸ typed

end Kernel.ReferentVersions
