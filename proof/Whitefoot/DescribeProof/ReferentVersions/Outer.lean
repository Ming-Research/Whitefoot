module

public import Whitefoot.DescribeProof.ReferentVersions.Calls

/-!
# Select the outer typed cuts of one parameter (#2199)

Writes can repeat and can name both a window and a part of it. Keep
only outermost prefixes among the usable cuts. A projection contributes
one possible cut per original index, even for a shorter subrange.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

private theorem outer_paths (P : Path → Prop) (xs : List Path) :
    ∃ cuts : List Path, cuts.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p) ∧
      (∀ q ∈ cuts, P q) ∧ ∀ p ∈ xs, P p → ∃ q ∈ cuts, q <+: p := by
  classical
  induction xs with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨cuts, sep, good, covers⟩ := ih
    by_cases add : P x ∧ ¬ ∃ q ∈ cuts, q <+: x
    · let rest := cuts.filter (fun q => decide (¬ x <+: q))
      have keep : ∀ q, q ∈ rest ↔ q ∈ cuts ∧ ¬ x <+: q := by simp [rest]
      refine ⟨x :: rest, List.pairwise_cons.mpr ⟨?_, List.Pairwise.filter _ sep⟩, ?_, ?_⟩
      · intro q mem
        obtain ⟨hq, off⟩ := (keep q).mp mem
        exact ⟨off, fun le => add.2 ⟨q, hq, le⟩⟩
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact add.1
        exact good q ((keep q).mp tail).1
      · intro p mem hp
        by_cases le : x <+: p
        · exact ⟨x, .head _, le⟩
        have ne : p ≠ x := fun eq => le (eq ▸ List.prefix_refl _)
        obtain ⟨q, hq, pre⟩ := covers p ((List.mem_cons.mp mem).resolve_left ne) hp
        exact ⟨q, .tail _ ((keep q).mpr ⟨hq, fun h => le (h.trans pre)⟩), pre⟩
    · refine ⟨cuts, sep, good, ?_⟩
      intro p mem hp
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Classical.byContradiction fun no => add ⟨hp, no⟩
      exact covers p tail hp

variable {σ : StateSetting} {row : List RowEntry} {d : FormalReads} {ty : σ.Ty}
  {h : Held} {w : Owned} {s : Store} {Q : Path → Prop} {q : Path}

/-- For an ordinary reference a cut has a genuine type path in the old
version and selects a replacement of that type in the new store. -/
def TypedCut (σ : StateSetting) (row : List RowEntry) (d : FormalReads)
    (ty : σ.Ty) (h : Held) (w : Owned) (s : Store) (q : Path) : Prop :=
  (∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ ∃ z, CutPath e h q z) ∧
  (d.mode.isSome = false → w.unmapped q = true ∧
    ∃ y, (captureContents s h).bind (·.at? q) = some y ∧ FitsPart σ ty w q y)

theorem FitsPart.present {y : Owned} (fit : FitsPart σ ty w q y) :
    ∃ old, w.at? q = some old := by
  cases q with
  | nil => exact ⟨w, by simp [Owned.at?]⟩
  | cons i rest =>
    obtain ⟨_, _, full, _⟩ := fit
    exact Option.isSome_iff_exists.mp full

def candidates (row : List RowEntry) : Held → List Path
  | .ref .. => row.map (fun e => e.path.below)
  | .range _ es _ => (List.range es.length).map (fun i => [i])
  | .owned _ => []

theorem TypedCut.listed (cut : TypedCut σ row d ty h w s q) : q ∈ candidates row h := by
  obtain ⟨e, mem, _, _, z, path⟩ := cut.1
  cases h with
  | owned => exact False.elim path
  | ref =>
    rw [candidates]
    exact List.mem_map.mpr ⟨e, mem, path.1.symm⟩
  | range =>
    obtain ⟨_, i, rfl, slot⟩ := path
    rw [candidates]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp slot).1, rfl⟩

theorem CallCuts.of_paths (range : d.mode.isSome = true → ∃ base es ks, h = .range base es ks)
    (written : ∀ p, Q p → ∃ q, TypedCut σ row d ty h w s q ∧ q <+: p) :
    ∃ cuts, CallCuts σ row d ty h Q w s cuts := by
  obtain ⟨cuts, apart, good, covers⟩ :=
    outer_paths (TypedCut σ row d ty h w s) (candidates row h)
  refine ⟨cuts, apart, ?_, fun q mem => (good q mem).1, ?_, range⟩
  · intro p hp
    obtain ⟨q, cut, pre⟩ := written p hp
    obtain ⟨r, mem, le⟩ := covers q cut.listed cut
    exact ⟨r, mem, le.trans pre⟩
  · intro plain q mem
    obtain ⟨clear, y, value, fit⟩ := (good q mem).2 plain
    obtain ⟨old, atOld⟩ := fit.present
    refine ⟨y, value, fit, fun ne => setAt_of_at ne atOld, ?_⟩
    rintro p ⟨tail, eq⟩ ne
    cases tail with
    | nil => exact absurd (by simpa using eq) ne
    | cons i rest =>
      have pre : p ++ [i] <+: q := ⟨rest, by simpa only [List.append_assoc, List.singleton_append] using eq⟩
      obtain ⟨_, _, _, parent, _⟩ := reaches_cut clear atOld p i pre
      rw [writeShapeAt_some, parent]
      rfl

end Kernel.ReferentVersions
