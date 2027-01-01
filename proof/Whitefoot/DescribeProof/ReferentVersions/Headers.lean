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

private theorem unchanged_parent (laid : DiffersAt N R w m)
    (closed : ∀ r s, N r → N (r ++ s)) (p : Path) (off : ¬ HeaderChange N R w m p) :
    writeShapeAt (some m) p = writeShapeAt (some w) p := by
  by_cases same : w.at? p = m.at? p
  · rw [writeShapeAt_some, writeShapeAt_some, same]
  have no : ¬ placesBelow N (tagsTo (some w) p) [] := by
    intro here
    exact off (.inl ⟨by simpa [placesBelow] using here, same⟩)
  have localDiff := laid.at_ closed p
  unfold SlotDiffers at localDiff
  rcases localDiff.resolve_left no with ⟨a, b⟩ | ⟨u, v, a, b, sub⟩
  · rw [writeShapeAt_some, writeShapeAt_some, a, b]
  cases sub with
  | named here => exact absurd here no
  | same => rw [writeShapeAt_some, writeShapeAt_some, a, b]
  | keyed layout _ _ => simp [writeShapeAt_some, a, b, Owned.writeShape, layout]
  | @parts _ _ hp t ps qs growth _ _ =>
    suffices len : ps.length = qs.length by simp [writeShapeAt_some, a, b, Owned.writeShape, len]
    rcases growth with len | ⟨room, _⟩
    · exact len
    · apply Classical.byContradiction
      intro diff
      refine off (.inr ⟨by simpa [placesBelow] using room, fun eq => diff ?_⟩)
      simpa [shapeAt_some, a, b, Owned.shape] using eq

private theorem unchanged_shape (laid : DiffersAt N R w m)
    (closed : ∀ r s, N r → N (r ++ s)) (p : Path) (off : ¬ HeaderChange N R w m p) :
    shapeAt (some m) p = shapeAt (some w) p :=
  shapeAt_of_parents (unchanged_parent laid closed p off)

/-- Equal defaults alone leave explicit cells unconstrained. Restrict
the difference to this subtree and check every named descendant. -/
private theorem unchanged_subtree (laid : DiffersAt N R w m)
    (closed : ∀ r s, N r → N (r ++ s)) (p : Path)
    (off : ∀ q, ¬ HeaderChange N R w m (p ++ q)) : m.at? p = w.at? p := by
  by_cases same : w.at? p = m.at? p
  · exact same.symm
  have no : ¬ placesBelow N (tagsTo (some w) p) [] := by
    intro here
    exact off [] (by rw [List.append_nil]; exact .inl ⟨by simpa [placesBelow] using here, same⟩)
  rcases (laid.at_ closed p).resolve_left no with ⟨a, b⟩ | ⟨u, v, a, b, sub⟩
  · exact b.trans a.symm
  rw [a, b]
  refine congrArg some (sub.settled ?_ ?_).symm
  · intro q named _ _
    have eq : w.at? (p ++ q) = m.at? (p ++ q) := by
      apply Classical.byContradiction
      intro diff
      refine off q (.inl ⟨?_, diff⟩)
      rw [tagsTo_append, Option.bind_some, a]
      exact named
    rwa [rel_at?_append, rel_at?_append m, a, b, Option.bind_some, Option.bind_some] at eq
  · intro q hp hp' tag ps qs _ _ hu hv
    have eq := unchanged_shape laid closed (p ++ q) (off q)
    rw [shapeAt_some, shapeAt_some, rel_at?_append, rel_at?_append w, a, b, Option.bind_some,
      Option.bind_some, hu, hv] at eq
    have len : qs.length = ps.length := congrArg (fun x : Bool × Nat × Nat => x.2.2)
      (Option.some.inj (Option.some.inj eq))
    exact Nat.le_of_eq len

/-- With no listed changes, even versions with different names have
the same content. The two versions must both be present. -/
theorem unchanged_header {σ : StateSetting} {pj : Bool} {ty : σ.Ty}
    (laid : DiffersAt (HeaderPlaces.namedAt σ [] pj ty) (HeaderPlaces.roomsAt σ [] pj ty) w m) :
    m = w := by
  exact (laid.settled (fun _ named => by simp [HeaderPlaces.namedAt] at named)
    (fun _ _ _ _ _ _ room => by simp [HeaderPlaces.roomsAt] at room)).symm

theorem FilledSlots.mixed (before : FilledSlots h (some w))
    (input : FilledSlots h (some x)) (mix : Mix w x m) : FilledSlots h (some m) := by
  intro base es ks cap i p slot v eq
  cases eq
  rcases mix.at [i] with left | right | ⟨_, _, _, _, _, full, _⟩
  · rw [left]
    exact before base es ks cap i p slot w rfl
  · rw [right]
    exact input base es ks cap i p slot x rfl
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
      ComparedAt t e h (some m)) : ValueAt σ row alive t root d ty h (some m) := by
  have full := filled_there there
  rw [actual] at full
  refine ⟨fun tracked => plan.rebuild laws (before.base tracked) ?_ ?_ there
      (fun e mem cat param => (agree e mem cat param).values), fun _ => rfl, fun _ => rfl,
    fun tracked => (before.filled tracked).mixed full mix, agree⟩
  · intro p off
    exact unchanged_parent laid closed p (fun h => off p h (List.prefix_refl _))
  · intro p off
    exact unchanged_subtree laid closed p (fun r h => (off _ h).2 (List.prefix_append p r))

/-- The selected symbolic input y agrees with the physical input x
at row cuts. Elsewhere the overlay can retain the entering version w. -/
theorem ValueAt.header (laws : StateLaws σ)
    (before : ValueAt σ row alive s root d ty h (some w))
    (incoming : ValueAt σ row alive t root d ty h (some y))
    (actual : captureContents t h = some x) (there : ReferentThere σ t ty h)
    (closed : ∀ r s, N r → N (r ++ s))
    (change : DiffersAt N R w y) (laid : DiffersAt N R w m)
    (takes : HeaderPlaces.MatchedTakes N m x) (room : HeaderPlaces.MatchedRoomy R m x) (mix : Mix w x m)
    (plan : CallCuts σ row d ty h (HeaderChange N R w m) w t cuts) :
    ValueAt σ row alive t root d ty h (some m) := by
  have agree : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ComparedAt t e h (some m) := by
    intro e mem cat param
    exact (incoming.compared e mem cat param).overlay actual closed change laid takes room mix
  exact before.assembled laws actual there closed laid mix plan agree

end Kernel.ReferentVersions
