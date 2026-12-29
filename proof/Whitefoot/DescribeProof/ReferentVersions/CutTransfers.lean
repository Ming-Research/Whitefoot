import Whitefoot.DescribeProof.ReferentVersions.Replacements
import Whitefoot.DescribeProof.ReferentVersions.Values
import Whitefoot.StateProof.Header.Written

/-!
# Restrict a call or a header to one row cut (#2199, #2240)

Use the same capture on both sides. For a run this fixes the physical
place at index i to the original es[i] even when a layout changes.
For an ordinary reference the prefix is exactly e.path.below. To take a
whole window this prefix must end at the window, before its length word.
-/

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
  · intro p hp tag ps qs grow l a1 b1
    refine room (cut ++ p) hp tag ps qs (by rw [tagsTo_append, Option.bind_some, held]; exact grow)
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
    by_cases empty : cut = []
    · rw [empty]
      exact .nil _
    obtain ⟨_, _, _, atParent, _⟩ := right cut.dropLast (cut.getLast empty)
      (by rw [List.dropLast_concat_getLast empty]; exact List.prefix_rfl)
    simp [HasAbove, atParent]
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
  refine congrArg some (overlay_at_cut diff overlay take grow ?_)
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

end Kernel.ReferentVersions
