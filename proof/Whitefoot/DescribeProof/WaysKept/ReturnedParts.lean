import Whitefoot.DescribeProof.Formed.Keys
import Whitefoot.DescribeProof.WaysKept.Replacements
import Whitefoot.DescribeProof.WaysKept.Returned

/-!
# The outermost parts written below a caller's value [TYPE-12]

The list of a call's writes can repeat a place or also name a place
inside it. Only the outermost parts are needed to rebuild the value.
-/

namespace Kernel.WaysKept

open StateProof StateProof.CallWrites

private def partsBelow (p : Place) (ws : List (String × Place)) : List Path :=
  (ws.filter fun x => p.covers x.2).map fun x => x.2.path.drop p.path.length

private theorem partsBelow_mem {p : Place} {ws : List (String × Place)} {q : Path} :
    q ∈ partsBelow p ws ↔ ∃ name, (name, p.below q) ∈ ws := by
  constructor
  · intro mem
    obtain ⟨⟨name, d⟩, hx, eq⟩ := List.mem_map.mp mem
    obtain ⟨listed, over⟩ := List.mem_filter.mp hx
    obtain ⟨r, rfl⟩ := covers_split (show p.covers d = true from over)
    change (p.path ++ r).drop p.path.length = q at eq
    rw [List.drop_left] at eq
    subst r
    exact ⟨name, listed⟩
  · rintro ⟨name, mem⟩
    exact List.mem_map.mpr ⟨(name, p.below q), List.mem_filter.mpr ⟨mem, ov_covers_below p q⟩,
      List.drop_left⟩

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

theorem returned_parts (laws : StateLaws σ) (returned : CallReturned σ st info v a b params result)
    {p : Place} {c d : Owned} {ty : σ.Ty} (left : ownedAt a.store p = some c)
    (right : ownedAt b.store p = some d) (typed : σ.typed c ty = true)
    (off : ∀ x ∈ callPlaces σ st info v a.store, x.2.covers p = false)
    (parts : ∀ name q, (name, p.below q) ∈ callPlaces σ st info v a.store →
      (∀ x ∈ callPlaces σ st info v a.store, x.2.covers (p.below q) = true → x.2 = p.below q) →
      (c.at? q).isSome = true ∧ ∃ el w, TypeLeads σ (tagsIn c) ty q el ∧
        d.at? q = some w ∧ σ.typed w el = true) : σ.typed d ty = true := by
  let ws := callPlaces σ st info v a.store
  obtain ⟨qs, apart, outer, all⟩ := outer_paths (partsBelow p ws)
  have below : ∀ x ∈ ws, x.2.overlaps p = true → ∃ r, x.2 = p.below r := by
    intro x hx hit
    rw [Place.overlaps, off x hx, Bool.false_or] at hit
    exact covers_split hit
  refine replacements_typed laws typed qs apart ?_ ?_
  · intro q hq
    obtain ⟨mem, first⟩ := outer q hq
    obtain ⟨name, written⟩ := partsBelow_mem.mp mem
    have top : ∀ x ∈ ws, x.2.covers (p.below q) = true → x.2 = p.below q := by
      rintro ⟨n, z⟩ hx over
      obtain ⟨r, eq⟩ := below (n, z) hx (overlaps_of_common over (ov_covers_below p q))
      change z = p.below r at eq
      subst z
      have pre := (List.prefix_append_right_inj p.path).mp (ov_covers_iff.mp over).2
      rw [first r (partsBelow_mem.mpr ⟨n, hx⟩) pre]
    obtain ⟨present, good⟩ := parts name q written top
    refine ⟨⟨?_, fun ne => ?_⟩, present, good⟩
    · intro y pre ne
      have above : (p.below y).covers (p.below q) = true :=
        ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
      have away : ∀ x ∈ ws, x.2.covers (p.below y) = false := by
        intro x hx
        refine Bool.eq_false_iff.mpr fun over => ?_
        rw [top x hx (ov_covers_trans over above)] at over
        exact ne (List.append_cancel_left (congrArg Place.path (covers_antisymm above over)))
      obtain ⟨hp, tag, ps, ts, l, r, len⟩ := aggregate_unwritten returned away ⟨_, written, above⟩
      unfold Place.below at l r
      rw [ownedAt_suffix, left, Option.bind_some] at l
      rw [ownedAt_suffix, right, Option.bind_some] at r
      simp [shapeAt_some, l, r, Owned.shape, len]
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp present
      exact setAt_of_at ne hw
  · intro y away
    have same := held_unwritten (p := p.below y) returned (by
      rintro ⟨name, z⟩ hx
      cases hit : z.overlaps p with
      | false => exact ov_apart_of_covers hit (ov_covers_refl _) (ov_covers_below _ _)
      | true =>
        obtain ⟨r, eq⟩ := below (name, z) hx hit
        change z = p.below r at eq
        subst z
        obtain ⟨q, hq, pre⟩ := all r (partsBelow_mem.mpr ⟨name, hx⟩)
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
