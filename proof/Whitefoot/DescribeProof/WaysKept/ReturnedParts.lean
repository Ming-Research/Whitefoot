module

public import Whitefoot.StateProof.CallWrites.Mixed
public import Whitefoot.DescribeProof.Returns.PartsReplaced
public import Whitefoot.DescribeProof.WaysKept.Returned

/-!
# The outermost parts written below a caller's value [TYPE-12]

The list of a call's writes can repeat a place or also name a place
inside it. Only the outermost parts are needed to rebuild the value. A part may lie
above the write that changed it, as what a written argument names does, whose value
after the call has its type as a whole.
-/

@[expose] public section


namespace Kernel.WaysKept

open StateProof StateProof.Writes StateProof.CallWrites DescribeProof.Returns DescribeProof.ReferencesSelect

def partsBelow (p : Place) (ws : List Place) : List Path :=
  (ws.filter fun x => p.covers x).map fun x => x.path.drop p.path.length

private theorem partsBelow_mem {p : Place} {ws : List Place} {q : Path} : q ∈ partsBelow p ws ↔ p.below q ∈ ws := by
  constructor
  · intro mem
    obtain ⟨d, hx, eq⟩ := List.mem_map.mp mem
    obtain ⟨listed, over⟩ := List.mem_filter.mp hx
    obtain ⟨r, rfl⟩ := covers_split (show p.covers d = true from over)
    change (p.path ++ r).drop p.path.length = q at eq
    rw [List.drop_left] at eq
    subst r
    exact listed
  · intro mem
    exact List.mem_map.mpr ⟨p.below q, List.mem_filter.mpr ⟨mem, ov_covers_below p q⟩, List.drop_left⟩

private theorem outer_paths (ps : List Path) :
    ∃ qs : List Path,
      (∀ q ∈ qs, q ∈ ps ∧ ∀ r ∈ ps, r <+: q → r = q) ∧
      ∀ r ∈ ps, ∃ q ∈ qs, q <+: r := by
  classical
  let qs := ps.filter fun q => decide (∀ r ∈ ps, r <+: q → r = q)
  have spec : ∀ q, q ∈ qs ↔ q ∈ ps ∧ ∀ r ∈ ps, r <+: q → r = q := by
    intro q
    simp only [qs, List.mem_filter, decide_eq_true_eq]
  refine ⟨qs, fun q h => (spec q).mp h, ?_⟩
  intro r hr
  obtain ⟨q, mem, pre, outer⟩ := outermost (Q := fun x => x ∈ ps) _ r (Nat.le_refl _) hr
  exact ⟨q, (spec q).mpr ⟨mem, outer⟩, pre⟩

private theorem head_shape {x y : Option Held} (h : RowKept.SameHead x y) :
    x.map Held.shape = y.map Held.shape := by
  cases h with
  | same => rfl
  | agg len => simp [Held.shape, len]
  | keyed numbers => simp [Held.shape, numbers]

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- **A value changed only below typed parts keeps its type.** `parts` are the places
`Y` below the value that a call's writes lie at or below: steps of the value's type
lead to each, and what it holds after the call has that type. None is at or above the
value itself. -/
theorem returned_parts (laws : StateLaws σ) (returned : CallReturned σ st info v a b params result)
    {p : Place} {c d : Owned} {ty : σ.Ty} (left : ownedAt a.store p = some c)
    (right : ownedAt b.store p = some d) (typed : σ.typed c ty = true) {Y : Place → Prop}
    (cover : ∀ x ∈ callPlaces σ st info v a.store, ∃ y, Y y ∧ y.covers x.2 = true)
    (off : ∀ y, Y y → y.covers p = false)
    (parts : ∀ q, Y (p.below q) → (c.at? q).isSome = true ∧ ∃ el w, TypeLeads σ (tagsIn c) ty q el ∧
      d.at? q = some w ∧ σ.typed w el = true) : σ.typed d ty = true := by
  classical
  let xs := callPlaces σ st info v a.store
  let ws : List Place := xs.attach.map fun x => Classical.choose (cover x.1 x.2)
  have made : ∀ w ∈ ws, Y w ∧ ∃ x ∈ xs, w.covers x.2 = true := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨(Classical.choose_spec (cover x.1 x.2)).1, x.1, x.2, (Classical.choose_spec (cover x.1 x.2)).2⟩
  have found : ∀ x ∈ xs, ∃ w ∈ ws, w.covers x.2 = true := fun x hx =>
    ⟨Classical.choose (cover x hx), List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩,
      (Classical.choose_spec (cover x hx)).2⟩
  obtain ⟨qs, outer, all⟩ := outer_paths (partsBelow p ws)
  have below : ∀ w ∈ ws, w.overlaps p = true → ∃ r, w = p.below r := by
    intro w hw hit
    rw [Place.overlaps, off w (made w hw).1, Bool.false_or] at hit
    exact covers_split hit
  have quiet (z : Place) (away : ∀ x ∈ xs, x.2.covers z = false) : SameShape a.store b.store z := by
    exact head_shape (head_unwritten returned away)
  have each : ∀ q ∈ qs, ∃ el : σ.Ty, Part a.store b.store (p.below q, el) ∧
      TypeLeads σ (tagsAt a.store p) ty q el := by
    intro q hq
    obtain ⟨mem, first⟩ := outer q hq
    obtain ⟨present, el, v', way, value, fit⟩ := parts q (made _ (partsBelow_mem.mp mem)).1
    obtain ⟨u, old⟩ := Option.isSome_iff_exists.mp present
    refine ⟨el, ⟨⟨u, ownedAt_get ?_⟩, ⟨v', ownedAt_get ?_, fit⟩, ?_⟩, by rwa [tagsAt_owned left]⟩
    · change ownedAt a.store (p.below q) = some u
      unfold Place.below
      rwa [ownedAt_suffix, left, Option.bind_some]
    · change ownedAt b.store (p.below q) = some v'
      unfold Place.below
      rwa [ownedAt_suffix, right, Option.bind_some]
    · intro z above strict
      refine quiet z fun x hx => Bool.eq_false_iff.mpr fun over => ?_
      obtain ⟨w, hw, up⟩ := found x hx
      have down := ov_covers_trans up over
      have hit : w.covers (p.below q) = true := ov_covers_trans down above
      obtain ⟨r, eq⟩ := below w hw (meets hit (ov_covers_below p q))
      subst w
      have pre := (List.prefix_append_right_inj p.path).mp (ov_covers_iff.mp hit).2
      rw [first r (partsBelow_mem.mpr hw) pre] at down
      exact Bool.false_ne_true (strict.symm.trans down)
  let selected := qs.attach.map fun q => (p.below q.val, Classical.choose (each q.val q.property))
  have named : ∀ x ∈ selected, Part a.store b.store x ∧
      ∃ q, x.1 = p.below q ∧ TypeLeads σ (tagsAt a.store p) ty q x.2 := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨part, way⟩ := Classical.choose_spec (each q.val q.property)
    exact ⟨part, q.val, rfl, way⟩
  obtain ⟨s, new⟩ := replaced laws selected fun x hx => (named x hx).1
  obtain ⟨w, now, fit⟩ := new.typed p ty c left typed fun x hx _ => (named x hx).2
  have same : s.get? p = b.store.get? p := by
    refine PlaceFrame.lookup_of_shapes fun z under => ?_
    by_cases hit : ∃ x ∈ selected, x.1.covers z = true
    · obtain ⟨x, hx, over⟩ := hit
      exact congrArg (Option.map Held.shape) (new.under x hx z over)
    refine (new.beside z fun x hx => Bool.eq_false_iff.mpr fun over => hit ⟨x, hx, over⟩).trans
      (quiet z fun x hx => Bool.eq_false_iff.mpr fun over => hit ?_)
    obtain ⟨y, hy, up⟩ := found x hx
    have down := ov_covers_trans up over
    obtain ⟨r, eq⟩ := below y hy (meets down under)
    subst y
    obtain ⟨q, hq, pre⟩ := all r (partsBelow_mem.mpr hy)
    have above : (p.below q).covers (p.below r) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
    exact ⟨_, List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩, ov_covers_trans above down⟩
  rw [ownedAt_eq, same, ← ownedAt_eq, right] at now
  cases now
  exact fit

end Kernel.WaysKept
