module

public import Whitefoot.DescribeProof.ReferentVersions.Calls

/-!
# Complete parameter versions at partial loop headers (#2199)

A name matters only where content changed. A room matters only where
the aggregate layout changed. In particular a wildcard does not require
a cut for a projected index outside the original capture.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {N R : PlaceSet} {w x y m : Owned} {h : Held}

def HeaderChange (N R : PlaceSet) (w m : Owned) (p : Path) : Prop :=
  (N (tagsTo (some w) p) ∧ w.at? p ≠ m.at? p) ∨
  (R (tagsTo (some w) p) ∧ shapeAt (some w) p ≠ shapeAt (some m) p)

private theorem unchanged_node (laid : DiffersAt N R w m)
    (closed : ∀ r s, N r → N (r ++ s)) (p : Path) (off : ¬ HeaderChange N R w m p) :
    m.at? p = w.at? p ∨ (shapeAt (some m) p = shapeAt (some w) p ∧
      (shapeAt (some m) p).join.isSome = true) := by
  by_cases same : w.at? p = m.at? p
  · exact .inl same.symm
  have no : ¬ placesBelow N (tagsTo (some w) p) [] := by
    intro here
    exact off (.inl ⟨by simpa [placesBelow] using here, same⟩)
  have localDiff := laid.at_ closed p
  unfold SlotDiffers at localDiff
  rcases localDiff.resolve_left no with ⟨a, b⟩ | ⟨u, v, a, b, sub⟩
  · exact .inl (b.trans a.symm)
  cases sub with
  | named here => exact absurd here no
  | same => exact .inl (b.trans a.symm)
  | parts growth _ _ =>
    right
    refine ⟨?_, by rw [shapeAt_some, b]; rfl⟩
    rcases growth with len | ⟨room, _⟩
    · simp [shapeAt_some, a, b, Owned.shape, len]
    · apply Classical.byContradiction
      intro diff
      exact off (.inr ⟨by simpa [placesBelow] using room, Ne.symm diff⟩)

/-- With no listed changes, even versions with different names have
the same content. The two versions must both be present. -/
theorem unchanged_header {σ : StateSetting} {pj : Bool} {ty : σ.Ty}
    (laid : DiffersAt (HeaderPlaces.namedAt σ [] pj ty) (HeaderPlaces.roomsAt σ [] pj ty) w m) :
    m = w := by
  apply Option.some.inj
  apply content_ext
  intro p
  exact unchanged_node laid (HeaderPlaces.named_closed _ _ _) p
    (by simp [HeaderChange, HeaderPlaces.namedAt, HeaderPlaces.roomsAt])

theorem FilledSlots.mixed (before : FilledSlots h (some w))
    (input : FilledSlots h (some x)) (mix : Mix w x m) : FilledSlots h (some m) := by
  intro base es ks cap v eq
  cases eq
  obtain ⟨tagW, slotsW⟩ := before base es ks cap w rfl
  obtain ⟨tagX, slotsX⟩ := input base es ks cap x rfl
  refine ⟨?_, fun i p slot => ?_⟩
  · cases mix with
    | left => exact tagW
    | right => exact tagX
    | parts _ _ _ head =>
      rcases head with head | head
      · cases head with
        | agg => exact tagW
        | keyed => cases tagW
      · cases head with
        | agg => exact tagX
        | keyed => cases tagX
  rcases mix.at [i] with left | right | ⟨_, _, _, _, _, full, _⟩
  · rw [left]
    exact slotsW i p slot
  · rw [right]
    exact slotsX i p slot
  · rw [full]
    rfl

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {root : String} {d : FormalReads}
  {ty : σ.Ty} {s t : Store} {cuts : List Path}

theorem ValueAt.assembled (laws : StateLaws σ)
    (before : ValueAt σ row alive s root d ty h (some w))
    (actual : captureContents t h = some x) (there : ReferentThere σ t ty h)
    (closed : ∀ r s, N r → N (r ++ s))
    (laid : DiffersAt N R w m) (mix : Mix w x m)
    (plan : CallCuts σ row d ty h (HeaderChange N R w m) w t cuts)
    (agree : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      AgreesAt t e h (some m)) : ValueAt σ row alive t root d ty h (some m) := by
  have full := filled_there there
  rw [actual] at full
  refine ⟨fun tracked => plan.rebuild laws (before.base tracked) ?_ ?_ there agree, fun _ => rfl,
    fun tracked => (before.filled tracked).mixed full mix, agree⟩
  · intro p off
    rcases unchanged_node laid closed p (fun h => off p h (List.prefix_refl _)) with eq | shape
    · rw [shapeAt_some, shapeAt_some, eq]
    exact shape.1
  · intro p off
    apply content_ext
    intro r
    simp only [shapeAt, ← rel_at?_append]
    exact unchanged_node laid closed (p ++ r) (fun h => (off _ h).2 (List.prefix_append p r))

/-- The selected symbolic input y agrees with the physical input x
at row cuts. Elsewhere the overlay can retain the entering version w. -/
theorem ValueAt.header (laws : StateLaws σ)
    (before : ValueAt σ row alive s root d ty h (some w))
    (incoming : ValueAt σ row alive t root d ty h (some y))
    (actual : captureContents t h = some x) (there : ReferentThere σ t ty h)
    (closed : ∀ r s, N r → N (r ++ s))
    (change : DiffersAt N R w y) (laid : DiffersAt N R w m)
    (takes : TakesAt N m x) (room : Roomy R m x) (mix : Mix w x m)
    (reach : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e h cut z → StateProof.Reaches m cut ∧ StateProof.Reaches x cut)
    (plan : CallCuts σ row d ty h (HeaderChange N R w m) w t cuts) :
    ValueAt σ row alive t root d ty h (some m) := by
  have agree : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      AgreesAt t e h (some m) := by
    intro e mem cat param cut z path
    have part := agrees_entry t e h cut z path
    rw [actual] at part
    change x.at? cut = ownedAt t z at part
    obtain ⟨left, right⟩ := reach e mem cat param cut z path
    exact (incoming.agrees e mem cat param).header_cut path part closed change laid takes room mix left right
  exact before.assembled laws actual there closed laid mix plan agree

end Kernel.ReferentVersions
