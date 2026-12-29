import Whitefoot.DescribeProof.Formed.Keys
import Whitefoot.DescribeProof.WaysKept.Replacements
import Whitefoot.DescribeProof.WaysKept.Returned

/-!
# The outermost parts written below a caller's value [TYPE-12]

The list of a call's writes can repeat a place or also name a place
inside it. Only the outermost parts are needed to rebuild the value. A part may lie
above the write that changed it, as what a written argument names does, whose value
after the call has its type as a whole.
-/

namespace Kernel.WaysKept

open StateProof StateProof.CallWrites

private def partsBelow (p : Place) (ws : List Place) : List Path :=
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
    ∃ qs : List Path, qs.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p) ∧
      (∀ q ∈ qs, q ∈ ps ∧ ∀ r ∈ ps, r <+: q → r = q) ∧
      ∀ r ∈ ps, ∃ q ∈ qs, q <+: r := by
  classical
  let qs := (ps.filter fun q => decide (∀ r ∈ ps, r <+: q → r = q)).eraseDups
  have spec : ∀ q, q ∈ qs ↔ q ∈ ps ∧ ∀ r ∈ ps, r <+: q → r = q := by
    intro q
    simp only [qs, List.mem_eraseDups, List.mem_filter, decide_eq_true_eq]
  refine ⟨qs, ?_, fun q h => (spec q).mp h, ?_⟩
  · have nodup : qs.Nodup := DescribeProof.Formed.nodup_erased _ _ (Nat.le_refl _)
    refine List.Pairwise.imp_of_mem (fun {p q} hp hq ne => ?_) nodup
    obtain ⟨pm, po⟩ := (spec p).mp hp
    obtain ⟨qm, qo⟩ := (spec q).mp hq
    exact ⟨fun pre => ne (qo p pm pre), fun pre => ne (po q qm pre).symm⟩
  · intro r hr
    obtain ⟨q, mem, pre, outer⟩ := outermost (Q := fun x => x ∈ ps) _ r (Nat.le_refl _) hr
    exact ⟨q, (spec q).mpr ⟨mem, outer⟩, pre⟩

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
  obtain ⟨qs, apart, outer, all⟩ := outer_paths (partsBelow p ws)
  have below : ∀ w ∈ ws, w.overlaps p = true → ∃ r, w = p.below r := by
    intro w hw hit
    rw [Place.overlaps, off w (made w hw).1, Bool.false_or] at hit
    exact covers_split hit
  refine replacements_typed laws typed qs apart ?_ ?_
  · intro q hq
    obtain ⟨mem, first⟩ := outer q hq
    have listed := partsBelow_mem.mp mem
    obtain ⟨isPart, x₀, hx₀, under⟩ := made _ listed
    have top : ∀ w ∈ ws, w.covers (p.below q) = true → w = p.below q := by
      intro w hw over
      obtain ⟨r, eq⟩ := below w hw (overlaps_of_common over (ov_covers_below p q))
      subst w
      have pre := (List.prefix_append_right_inj p.path).mp (ov_covers_iff.mp over).2
      rw [first r (partsBelow_mem.mpr hw) pre]
    obtain ⟨present, good⟩ := parts q isPart
    refine ⟨⟨?_, fun ne => ?_⟩, present, good⟩
    · intro y pre ne
      have above : (p.below y).covers (p.below q) = true :=
        ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
      have away : ∀ x ∈ xs, x.2.covers (p.below y) = false := by
        intro x hx
        refine Bool.eq_false_iff.mpr fun over => ?_
        obtain ⟨w, hw, up⟩ := found x hx
        have down := ov_covers_trans up over
        rw [top w hw (ov_covers_trans down above)] at down
        exact ne (List.append_cancel_left (congrArg Place.path (covers_antisymm above down)))
      rcases parent_unwritten returned away ⟨x₀, hx₀, ov_covers_trans above under⟩ with
        ⟨_, _, _, _, l, r, len⟩ | ⟨_, _, l, r, len⟩ <;>
        unfold Place.below at l r <;>
        rw [ownedAt_suffix, left, Option.bind_some] at l <;>
        rw [ownedAt_suffix, right, Option.bind_some] at r
      · simp [shapeAt_some, l, r, Owned.shape, len]
      · simp [shapeAt_some, l, r, Owned.shape]
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp present
      exact setAt_of_at ne hw
  · intro y away
    have same := held_unwritten (p := p.below y) returned (by
      intro x hx
      obtain ⟨w, hw, up⟩ := found x hx
      refine ov_apart_of_covers (x := w) (y := p.below y) ?_ up (ov_covers_refl _)
      cases hit : w.overlaps p with
      | false => exact ov_apart_of_covers hit (ov_covers_refl _) (ov_covers_below _ _)
      | true =>
        obtain ⟨r, eq⟩ := below w hw hit
        subst w
        obtain ⟨q, hq, pre⟩ := all r (partsBelow_mem.mpr hw)
        obtain ⟨no, nor⟩ := away q hq
        apply ov_overlaps_false
        intro _
        refine ⟨fun sub => no (pre.trans ((List.prefix_append_right_inj p.path).mp sub)), ?_⟩
        intro sub
        exact (List.prefix_or_prefix_of_prefix pre ((List.prefix_append_right_inj p.path).mp sub)).elim no nor)
    have eq : ownedAt a.store (p.below y) = ownedAt b.store (p.below y) := by unfold ownedAt; rw [same]
    unfold Place.below at eq
    rwa [ownedAt_suffix, ownedAt_suffix, left, right, Option.bind_some, Option.bind_some] at eq

end Kernel.WaysKept
