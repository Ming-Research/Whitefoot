module

public import Whitefoot.DescribeProof.ReferentVersions.Replacements
public import Whitefoot.DescribeProof.ReferentVersions.CutNodes
public import Whitefoot.DescribeProof.AlikeContents
public import Whitefoot.DescribeProof.ReferentVersions.Values
public import Whitefoot.DescribeProof.Returns.ObservationOverlay
public import Whitefoot.StateProof.Header.Written

/-!
# Restrict a call or a header to one row cut (#2199, #2240)

Use the same capture on both sides. For a run this fixes the physical
place at index i to the original es[i] even when a layout changes.
For an ordinary reference the prefix is exactly e.path.below. To take a
whole window this prefix must end at the window, before its length word.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {s t : Store} {e : RowEntry} {h : Held} {cut : Path} {z : Place}
  {old input final incoming : Owned} {N R : PlaceSet}

/-- For a window field the caller supplies the prefix ending at the
field. An entry for its length alone has a longer prefix. -/
theorem ValueAt.reference_cut {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {root : String}
    {d : FormalReads} {ty : σ.Ty} {base : Place} {keys : List Place}
    (value : ValueAt σ row alive s root d ty (.ref base keys) (some old))
    (member : e ∈ row) (writes : e.cat = .writes) (param : e.path.param = d.parameter)
    (prefix_ : cut = e.path.below) : old.at? cut = ownedAt s (base.below cut) :=
  value.agrees e member writes param cut _ ⟨prefix_, rfl⟩

/-- The index refers to the saved list, even for a noncontiguous run. -/
theorem ValueAt.range_cut {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {root : String}
    {d : FormalReads} {ty : σ.Ty} {base : RunBase} {es keys : List Place} {i : Nat}
    (value : ValueAt σ row alive s root d ty (.range base es keys) (some old))
    (member : e ∈ row) (writes : e.cat = .writes) (param : e.path.param = d.parameter)
    (whole : e.path.steps = []) (slot : es[i]? = some z) : old.at? [i] = ownedAt s z :=
  value.agrees e member writes param [i] z ⟨whole, i, rfl, slot⟩

/-- A selected subrange has its own numbering. Identify the two slots
by their common place, without assuming that either slot is occupied. -/
theorem AgreesAt.projected_cut {src : RangeSource} {base : Option Place} {c : String}
    {b d : RunBase} {es ks ps qs : List Place} {i j : Nat} {selected : Owned}
    (agree : AgreesAt s e (.range b es ks) (some old)) (whole : e.path.steps = [])
    (projected : src.projection = some c) (apart : placesApart es = true)
    (parent : es[j]? = some z) (child : ps[i]? = some z)
    (contents : src.contents base (some (.range b es ks)) (some (.range d ps qs)) (some old) = some selected) :
    selected.at? [i] = ownedAt s z := by
  obtain ⟨xs, rfl, slots⟩ := HeaderPlaces.contents_slots contents
  obtain ⟨path, atRoot, value⟩ := slots i z child
  have original := versionPath_projected (b := b) (ks := ks) projected base apart parent
  obtain rfl := Option.some.inj (atRoot.symm.trans original)
  rw [at_part, get?_ofList, value]
  exact agree [j] z ⟨whole, j, rfl, parent⟩

/-- For a complete cut, its presence and the absence of map steps
supply the layout witness required by the header. -/
theorem reaches_cut {w x : Owned} (clear : w.unmapped cut = true)
    (present : w.at? cut = some x) : StateProof.Reaches w cut := by
  rintro p i ⟨rest, eq⟩
  have split : cut = p ++ (i :: rest) := by
    simpa only [List.append_assoc, List.singleton_append] using eq.symm
  have plain := unmapped_iff.1 clear p (i :: rest) split (List.cons_ne_nil _ _)
  rw [split, rel_at?_append] at present
  obtain ⟨u, atParent, found⟩ := Option.bind_eq_some_iff.1 present
  rw [at_cons u i rest] at found
  obtain ⟨v, atSlot, _⟩ := Option.bind_eq_some_iff.1 found
  cases u with
  | keyed m => exact absurd atParent (plain m)
  | agg hp tag ps =>
    refine ⟨hp, tag, ps, atParent, ?_⟩
    rw [at_part] at atSlot
    cases get : ps.get? i with
    | none => rw [get] at atSlot; cases atSlot
    | some y => exact get?_lt ps i y get
  | _ => simp [Owned.at?] at atSlot

/-- Any suffix of the version cut selects the same content at the
physical place, including a vacant slot. -/
theorem AgreesAt.suffix (agree : AgreesAt s e h (some old))
    (path : CutPath e h cut z) (r : Path) :
    old.at? (cut ++ r) = ownedAt s (z.below r) := by
  have atCut : old.at? cut = ownedAt s z := agree cut z path
  rw [rel_at?_append, atCut]
  exact (ownedAt_suffix s z r).symm

/-- The caller supplies preservation in the store outside the actual
writes and the interpretation of the call input at this cut. -/
theorem AgreesAt.call_cut {Q : Path → Prop} (before : AgreesAt s e h (some old))
    (path : CutPath e h cut z) (actual : input.at? cut = ownedAt t z)
    (mix : Mixed Q old input final) (layout : ∀ q, Q q → Due Q old input q)
    (kept : ∀ r, (∀ q, Q q → ¬ q <+: (cut ++ r) ∧ ¬ (cut ++ r) <+: q) →
      ownedAt s (z.below r) = ownedAt t (z.below r)) :
    final.at? cut = ownedAt t z := by
  refine Eq.trans (mixed_at_cut mix layout cut ?_) actual
  rintro _ ⟨r, rfl⟩ off
  rw [before.suffix path, kept r off, rel_at?_append, actual]
  exact ownedAt_suffix t z r

open StateProof.HeaderPlaces StateProof.FollowsProof

/-- At a cut the captured endpoint and the intervening nodes suffice,
including for a vacant endpoint or a captured ordinal. -/
theorem ComparedAt.overlay (before : ComparedAt s e h (some incoming))
    (actual : captureContents s h = some input)
    (closed : ∀ r u, N r → N (r ++ u))
    (change : DiffersAt N R old incoming) (laid : DiffersAt N R old final)
    (takes : MatchedTakes N final input) (room : MatchedRoomy R final input) (mix : Mix old input final) :
    ComparedAt s e h (some final) := by
  have result (r : Path) (z : Place) (path : CutPath e h r z) :
      final.at? r = input.at? r ∧ ∀ q : Path, q <+: r → q ≠ r →
        (final.at? q).map Owned.node = (input.at? q).map Owned.node := by
    have parents := before.nodes r z path
    have value := before.values.below path (List.prefix_refl _)
    rw [actual] at parents value
    exact cut_overlay closed change laid takes room mix parents value
  constructor
  · intro r z path
    have atCut := agrees_entry s e h r z path
    rw [actual] at atCut
    exact (result r z path).1.trans atCut
  · intro r z path
    rw [actual]
    exact (result r z path).2

theorem mixed_nodes (mix : Mix old input final) {q : Path}
    (same : nodeAt (some old) q = nodeAt (some input) q) :
    nodeAt (some final) q = nodeAt (some input) q := by
  simp only [nodeAt, Option.bind_some] at same ⊢
  rcases mix.at q with eq | eq | ⟨a, b, c, ha, hb, hc, child⟩
  · rwa [eq]
  · rw [eq]
  rw [ha, hb] at same
  rw [hc, hb]
  exact congrArg some (FormsProof.mix_node child (Option.some.inj same))

/-- On the first edge the overlay chooses between operands already
equal at the cut and of the same nodes above it. -/
theorem ComparedAt.initial_overlay (before : ComparedAt s e h (some old))
    (actual : captureContents s h = some input) (mix : Mix old input final) :
    ComparedAt s e h (some final) := by
  constructor
  · intro r z path
    have left : old.at? r = ownedAt s z := before.values r z path
    have right := agrees_entry s e h r z path
    rw [actual, Option.bind_some] at right
    exact (mix.at_same (left.trans right.symm)).trans left
  · intro r z path y pre ne
    have same := before.nodes r z path y pre ne
    rw [actual] at same ⊢
    exact mixed_nodes mix same

end Kernel.ReferentVersions
