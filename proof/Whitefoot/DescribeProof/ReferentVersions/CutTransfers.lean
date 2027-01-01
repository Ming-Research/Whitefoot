module

public import Whitefoot.DescribeProof.ReferentVersions.Replacements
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

/-- Descend into an existing subvalue without any assumption about
occupancy at the end of the suffix. -/
private theorem reach_more {a b : Owned} {q r : Path}
    (first : StateProof.Reaches a q) (atCut : a.at? q = some b) (rest : StateProof.Reaches b r) :
    StateProof.Reaches a (q ++ r) := by
  induction q generalizing a with
  | nil =>
    rw [Writes.at_nil] at atCut
    cases atCut
    exact rest
  | cons i q ih =>
    obtain ⟨hp, tag, ps, head, _⟩ := first [] i ⟨q, rfl⟩
    rw [Writes.at_nil] at head
    cases head
    obtain ⟨u, slot, last⟩ := Option.bind_eq_some_iff.1
      ((rel_at?_append (.agg hp tag ps) [i] q).symm.trans atCut)
    have tail := StateProof.Reaches.below (x := [i]) (y := q) first slot
    rw [at_part] at slot
    exact (ih tail last).cons slot

/-- Both sets are restricted by the tagged path of the overlay.
The actual operand may have different siblings above the cut. -/
theorem restrict_overlay {a b : Owned} (takes : TakesAt N final input) (room : Roomy R final input)
    (left : StateProof.Reaches final cut)
    (held : final.at? cut = some a) (actual : input.at? cut = some b) :
    TakesAt (placesBelow N (tagsTo (some final) cut)) a b ∧
    Roomy (placesBelow R (tagsTo (some final) cut)) a b := by
  constructor
  · intro p named l r
    have above : HasAbove input (cut ++ p) := by
      by_cases empty : p = []
      · rw [empty, List.append_nil]
        exact .of_value actual
      unfold HasAbove
      rw [List.dropLast_append_of_ne_nil empty, rel_at?_append, actual, Option.bind_some]
      exact r
    have eq := takes (cut ++ p) (by rw [tagsTo_append, Option.bind_some, held]; exact named)
      (reach_more left held l) above
    rwa [rel_at?_append, rel_at?_append input, held, actual, Option.bind_some, Option.bind_some] at eq
  · intro p hp hp' tag ps qs grow l a1 b1
    refine room (cut ++ p) hp hp' tag ps qs (by rw [tagsTo_append, Option.bind_some, held]; exact grow)
      (reach_more left held l) ?_ ?_
    · rw [rel_at?_append, held]
      exact a1
    · rw [rel_at?_append, actual]
      exact b1

/-- Along a path outside the overlay's writes, the tagged prefix
can be read from either the old version or the overlay. -/
private theorem tags_kept (laid : DiffersAt N R old final) :
    (∀ r s, N r → N (r ++ s)) → ∀ p, ¬ N (tagsTo (some final) p) →
      tagsTo (some old) p = tagsTo (some final) p := by
  induction laid with
  | named here => exact fun closed _ off => absurd (closed [] _ here) off
  | same => exact fun _ _ _ => rfl
  | @parts N R hp t ps qs _ one _ ih =>
    intro closed p off
    cases p with
    | nil => rfl
    | cons i p =>
      rw [tagsTo_agg] at off
      rw [tagsTo_agg, tagsTo_agg]
      have no : ¬ N [(some t, i)] := fun h => off (closed [(some t, i)] _ h)
      cases hu : (ps.get? i).join with
      | none => rw [(one i no).1 hu]
      | some u =>
        cases hv : (qs.get? i).join with
        | none => rw [(one i no).2 hv] at hu; cases hu
        | some v =>
          rw [hv] at off
          exact congrArg _ (ih i u v hu hv (fun r s => closed ((some t, i) :: r) s) p off)

/-- The symbolic input need agree with the physical operand only at
the cut. A named cut is taken directly. Otherwise its tags agree with
the entering tags and both restrictions use that same prefix. -/
theorem AgreesAt.header_cut (agree : AgreesAt t e h (some incoming))
    (path : CutPath e h cut z) (actual : input.at? cut = ownedAt t z)
    (closed : ∀ r s, N r → N (r ++ s))
    (change : DiffersAt N R old incoming) (laid : DiffersAt N R old final)
    (takes : TakesAt N final input) (room : Roomy R final input) (mix : Mix old input final)
    (left : StateProof.Reaches final cut) (right : StateProof.Reaches input cut) :
    final.at? cut = ownedAt t z := by
  have same : incoming.at? cut = input.at? cut := (agree cut z path).trans actual.symm
  refine Eq.trans ?_ actual
  by_cases named : N (tagsTo (some final) cut)
  · apply takes cut named left
    rcases right.part none with rfl | ⟨_, above, _⟩
    · exact .nil _
    · exact above
  have localChange := change.at_ closed cut
  have localLaid := laid.at_ closed cut
  have tags := tags_kept laid closed cut named
  unfold SlotDiffers at localChange localLaid
  rw [tags, same] at localChange
  rw [tags] at localLaid
  have no : ¬ placesBelow N (tagsTo (some final) cut) [] := by simpa [placesBelow] using named
  rcases localChange.resolve_left no with ⟨noneOld, noneInput⟩ | ⟨o, x, ho, hx, diff⟩
  · rcases localLaid.resolve_left no with ⟨_, noneFinal⟩ | ⟨_, _, ho, _⟩
    · exact noneFinal.trans noneInput.symm
    · rw [noneOld] at ho
      cases ho
  rcases localLaid.resolve_left no with ⟨noneOld, _⟩ | ⟨o', y, ho', hy, overlay⟩
  · rw [noneOld] at ho
    cases ho
  cases Option.some.inj (ho.symm.trans ho')
  obtain ⟨take, grow⟩ := restrict_overlay takes room left hy hx
  rw [hy, hx]
  refine congrArg some (Mix.settled ?_ diff overlay take grow)
  have localMix := Mix.at cut mix
  rw [ho, hx, hy] at localMix
  rcases localMix with eq | eq | ⟨_, _, _, a, b, c, m⟩
  · cases eq
    exact .left _ _
  · cases eq
    exact .right _ _
  · cases a
    cases b
    cases c
    exact m

variable {y : Path}

private theorem same_shape {x z : Owned} (same : SameParts x z)
    (heap : z.heap? = x.heap?) : z.shape = x.shape := by
  cases same with
  | agg _ _ _ _ _ len =>
    simp only [Owned.heap?, Option.some.injEq] at heap
    simp only [Owned.shape, len, heap]
  | keyed => rfl

private theorem mixed_shape {o x z : Option Owned} (mix : OMix o x z)
    (heap : o.map Owned.heap? = x.map Owned.heap?) :
    z.map Owned.shape = o.map Owned.shape ∨ z.map Owned.shape = x.map Owned.shape := by
  rcases mix with rfl | rfl | ⟨_, _, _, rfl, rfl, rfl, mix⟩
  · exact .inl rfl
  · exact .inr rfl
  cases mix with
  | left => exact .inl rfl
  | right => exact .inr rfl
  | parts _ _ _ head storage _ _ _ =>
    have eq := Option.some.inj heap
    have right := storage.elim (·.trans eq) id
    rcases head with l | r
    · exact .inl (congrArg some (same_shape l (right.trans eq.symm)))
    · exact .inr (congrArg some (same_shape r right))

private theorem heap_at_shape (w : Owned) :
    (w.at? y).map Owned.heap? = (shapeAt (some w) y).map (Option.map Prod.fst) := by
  rw [shapeAt_some]
  cases w.at? y with
  | none => rfl
  | some v => cases v <;> rfl

/-- At an equal ancestor both choices of storage and both choices of
part count agree, even when the overlay chooses them independently. -/
theorem overlay_same_shape (mix : Mix old input final)
    (same : shapeAt (some old) y = shapeAt (some input) y) :
    shapeAt (some final) y = shapeAt (some input) y := by
  have heap : (old.at? y).map Owned.heap? = (input.at? y).map Owned.heap? := by
    rw [heap_at_shape old, heap_at_shape input, same]
  rcases mixed_shape (mix.at y) heap with eq | eq
  · exact eq.trans same
  · exact eq

private theorem aggregate_at {w : Owned} {hp : Bool} {tag : Nat} {ps : Parts}
    (eq : shapeAt (some w) y = some (Owned.agg hp tag ps).shape) :
    ∃ qs, w.at? y = some (.agg hp tag qs) ∧ qs.length = ps.length := by
  rw [shapeAt_some] at eq
  obtain ⟨a, atY, shape⟩ := Option.map_eq_some_iff.mp eq
  cases a with
  | agg h t qs =>
    simp only [Owned.shape, Option.some.injEq, Prod.mk.injEq] at shape
    obtain ⟨rfl, rfl, len⟩ := shape
    exact ⟨qs, atY, len⟩
  | _ => cases shape

/-- At an unnamed prefix the overlay can retain the old shape only
if it has enough slots for the input. Growth of the incoming version
then bounds the slot count in the other direction. -/
private theorem overlay_shape (closed : ∀ r s, N r → N (r ++ s))
    (change : DiffersAt N R old incoming) (laid : DiffersAt N R old final)
    (takes : TakesAt N final input) (room : Roomy R final input) (mix : Mix old input final)
    (left : StateProof.Reaches final y) (right : StateProof.Reaches input y)
    (same : shapeAt (some incoming) y = shapeAt (some input) y) :
    shapeAt (some final) y = shapeAt (some input) y := by
  by_cases named : N (tagsTo (some final) y)
  · have above : HasAbove input y := by
      rcases right.part none with rfl | ⟨_, above, _⟩
      · exact .nil _
      · exact above
    rw [shapeAt_some, shapeAt_some, takes y named left above]
  have diff := change.at_ closed y
  unfold SlotDiffers at diff
  rw [tags_kept laid closed y named] at diff
  have no : ¬ placesBelow N (tagsTo (some final) y) [] := by simpa [placesBelow] using named
  -- The overlay can choose storage separately from its part count.
  -- Outside the writes both sources agree on storage.
  have heap : (old.at? y).map Owned.heap? = (input.at? y).map Owned.heap? := by
    rw [heap_at_shape input, ← same, ← heap_at_shape incoming]
    rcases diff.resolve_left no with ⟨l, r⟩ | ⟨_, _, l, r, d⟩
    · rw [l, r]
    rw [l, r]
    cases d with
    | named here => exact absurd here no
    | same | parts => rfl
  rcases mixed_shape (Mix.at y mix) heap with first | second
  · have kept : shapeAt (some final) y = shapeAt (some old) y := first
    rcases diff.resolve_left no with ⟨empty, empty'⟩ | ⟨o, x, ho, hx, d⟩
    · rw [kept, ← same, shapeAt_some, shapeAt_some, empty, empty']
    rw [shapeAt_some old, ho, Option.map_some] at kept
    have source := same.symm
    rw [shapeAt_some incoming, hx, Option.map_some] at source
    cases d with
    | named here => exact absurd here no
    | same => exact kept.trans source.symm
    | @parts _ _ hp tag ps qs sizes _ _ =>
      obtain ⟨fs, hf, nf⟩ := aggregate_at kept
      obtain ⟨xs, hi, ni⟩ := aggregate_at source
      have len : ps.length = qs.length := by
        rcases sizes with eq | ⟨grow, le⟩
        · exact eq
        have fits := room y hp hp tag fs xs (by simpa [placesBelow] using grow) left hf hi
        omega
      simp only [kept, source, Owned.shape, len]
  · exact second

theorem ComparedAt.header (before : ComparedAt s e h (some incoming))
    (actual : captureContents s h = some input)
    (closed : ∀ r u, N r → N (r ++ u))
    (change : DiffersAt N R old incoming) (laid : DiffersAt N R old final)
    (takes : TakesAt N final input) (room : Roomy R final input) (mix : Mix old input final)
    (reach : ∀ r z, CutPath e h r z → StateProof.Reaches final r ∧ StateProof.Reaches input r) :
    ComparedAt s e h (some final) := by
  constructor
  · intro r z path
    have atCut := agrees_entry s e h r z path
    rw [actual, Option.bind_some] at atCut
    obtain ⟨left, right⟩ := reach r z path
    exact before.values.header_cut path atCut closed change laid takes room mix left right
  · intro r z path y pre ne
    obtain ⟨left, right⟩ := reach r z path
    have same := before.above r z path y pre ne
    rw [actual] at same ⊢
    exact overlay_shape closed change laid takes room mix (left.above pre) (right.above pre) same

/-- Along the one path of an ordinary reference the comparison follows the
overlay by itself, also where the path leads to no part. The slots of a range
are reached in both contents. -/
theorem ComparedAt.overlay (before : ComparedAt s e h (some incoming))
    (actual : captureContents s h = some input)
    (closed : ∀ r u, N r → N (r ++ u))
    (change : DiffersAt N R old incoming) (laid : DiffersAt N R old final)
    (takes : TakesAt N final input) (room : Roomy R final input) (mix : Mix old input final)
    (slots : ∀ base es ks, h = .range base es ks → ∀ r z, CutPath e h r z →
      StateProof.Reaches final r ∧ StateProof.Reaches input r) :
    ComparedAt s e h (some final) := by
  cases h with
  | owned => cases actual
  | range base es ks => exact before.header actual closed change laid takes room mix (slots base es ks rfl)
  | ref base ks =>
    have path : CutPath e (.ref base ks) e.path.below (base.below e.path.below) := ⟨rfl, rfl⟩
    have along : ReadAlong (some incoming) (some input) e.path.below := by
      rw [← actual]
      exact ⟨before.values.below path (List.prefix_refl _),
        before.values.shapes path (before.above _ _ path) (List.prefix_refl _)⟩
    have result := along.overlay change laid takes room mix
    rw [← actual] at result
    constructor
    · intro q z atCut
      obtain ⟨rfl, rfl⟩ := atCut
      exact result.1.trans (agrees_entry _ e _ _ _ path)
    · intro q z atCut y pre _
      obtain ⟨rfl, rfl⟩ := atCut
      exact result.2 y pre

/-- On the first edge the overlay chooses between operands already
equal at the cut and of the same shape above it. -/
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
    have same := before.above r z path y pre ne
    rw [actual] at same ⊢
    exact overlay_same_shape mix same

end Kernel.ReferentVersions
