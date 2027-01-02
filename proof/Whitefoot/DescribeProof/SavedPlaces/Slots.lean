module

public import Whitefoot.StateProof.PlacesSeen
public import Whitefoot.StateProof.Fits
public import Whitefoot.DescribeProof.SavedPlaces.Captures
public import Whitefoot.DescribeProof.HeldReferences.Settle
public import Whitefoot.DescribeProof.SavedPlaces.SlotsPresent
public import Whitefoot.StateProof.Header.KeptPlaces

/-!
# Reading a slot below a saved place [REF-4]

The store uses physical addresses. A projected parameter starts instead
with an index into its entry capture. Relate the two before asking for
space at a slot, so only the formal's version can need a separate bound.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.NamedPlaces StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root ev : String}

/-- The current value under a root is the store viewed from the
places of the entry capture, even after the parameter was rebound. -/
theorem root_storeView (cover : CoversUnder σ S a v) (caps : Captured S v a)
    (ver : S.rootVer root = some ev) :
    ownedOf (rootContent S a root) = storeView (S.projectionOf root) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) a.store := by
  have mem : (root, ev) ∈ S.roots := mem_of_lookup _ ver
  unfold rootContent
  rw [cover.2.1]
  cases formal : S.formal? root with
  | none =>
    have proj : S.projectionOf root = none := by unfold State.projectionOf; rw [formal]; rfl
    rw [proj]
    obtain ⟨p, pos, _⟩ := cover.2.2.2.1 (root, ev) mem
    change a.place root = some p at pos
    rw [pos]
    change ownedOf (a.store.get? p) = ownedAt a.store p
    unfold ownedAt
    cases a.store.get? p with
    | none => rfl
    | some g => cases g <;> rfl
  | some d =>
    obtain ⟨p, g, ty, pos, value, _, typed⟩ := formal_captured cover mem formal
    have captured := (caps root ev d mem formal).symm.trans value
    rw [projection_of_formal formal, pos]
    dsimp only
    rw [captured, Option.bind_some]
    cases g with
    | owned => cases typed
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨mode, eq⟩, _⟩ := typed
      subst q
      rw [Option.isNone_iff_eq_none.1 mode]
      cases h : captureContents a.store (.ref p ks) with
      | none =>
        change ownedAt a.store p = none at h
        exact h.symm
      | some y =>
        change ownedAt a.store p = some y at h
        exact h.symm
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      rw [typed.1.1.1.1, ite_eq_left rfl]
      change some (projectRange a.store es) =
        (contentIn (evalAll σ v S) d.capture).bind (captureContents a.store)
      rw [value]
      rfl

/-- For an ordinary root, the current version supplies exactly the
store's content, including when the whole root is vacant. -/
theorem ordinary_content (cover : CoversUnder σ S a v) (ver : S.rootVer root = some ev)
    (ordinary : S.formal? root = none) :
    contentValue (evalAll σ v S) ev = ownedOf (rootContent S a root) := by
  obtain ⟨p, pos, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  change a.place root = some p at pos
  dsimp only at agree
  unfold RootAgreement at agree
  rw [ordinary] at agree
  unfold rootContent contentValue
  rw [ordinary, pos, Option.bind_some, ← agree.1]
  cases a.store.get? p with
  | none => rfl
  | some g => cases g <;> rfl

/-- Finding a value bounds every index along an aggregate path. A
sparse map would instead return a default even for an absent key. -/
theorem stands_of_present {o : Option Owned} {path : Path}
    (clear : ∀ w, o = some w → w.unmapped path = true)
    (present : (o.bind (·.at? path)).isSome = true) : Stands o path := by
  intro r i s eq
  cases o with
  | none => cases present
  | some w =>
    have noMap := unmapped_iff.1 (clear w rfl) r (i :: s) eq (List.cons_ne_nil _ _)
    rw [Option.bind_some, eq, rel_at?_append] at present
    rw [Option.bind_some]
    cases part : w.at? r with
    | none => rw [part] at present; cases present
    | some u =>
      rw [part, Option.bind_some] at present
      cases u with
      | keyed m => exact absurd part (noMap m)
      | agg hp t ps =>
        refine ⟨hp, t, ps, rfl, ?_⟩
        rw [Owned.at?] at present
        cases get : ps.get? i with
        | none => rw [get] at present; cases present
        | some y => exact get?_lt ps i y get
      | _ => cases present

/-- Capture checks supply the occupied slots of the store. They do
not read a parameter's older version. -/
theorem physical_slots {base : RunBase} {es ks : List Place} {ty target : σ.Ty}
    {s : Store} {mode : RangeMode}
    (typed : captureTyped σ target (some mode) s base.toPlace (.range base es ks) = true)
    (clear : ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      ∀ w, ownedAt s base.toPlace = some w → w.unmapped (σ.toRelSetting.slotPath ty k) = true) :
    ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      Stands (ownedAt s base.toPlace) (σ.toRelSetting.slotPath ty k) := by
  intro k mem
  refine stands_of_present (clear k mem) ?_
  simp only [captureTyped, Bool.and_eq_true] at typed
  obtain ⟨_, _, slots⟩ := (Option.any_eq_true _ _).1 typed.2
  have held := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 slots _ mem)).2
  obtain ⟨y, value, _⟩ := (Option.any_eq_true _ _).1 held
  rw [← ownedAt_suffix]
  exact Option.isSome_iff_exists.2 ⟨y, value⟩

/-- Where the check of the tags names a place below a parameter's referent, the store's
tags above it are those of the version. -/
theorem tags_kept (laws : StateLaws σ) (cover : CoversUnder σ S a v) (ver : S.rootVer root = some ev) {d : FormalReads}
    (formal : S.formal? root = some d) {g : Held} (alike : tagsAlike σ S v a root (some g) = true) {p : Place}
    (mem : p ∈ heldPlaces g) {q : Path}
    (lands : LandsFrom (S.projectionOf root) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p q) :
    TagsKept (ownedOf (rootContent S a root)) (contentValue (evalAll σ v S) ev) q := by
  unfold tagsAlike at alike
  dsimp only at alike
  rw [formal, ver] at alike
  simp only [Option.isNone_some, Bool.false_or, Option.bind_some] at alike
  have one := List.all_eq_true.1 alike p (List.mem_flatMap.2 ⟨g, List.mem_cons_self, mem⟩)
  have path := path_of_lands (src := ⟨root, "", S.projectionOf root, []⟩) (capture_apart laws cover ver) lands
  rw [path, Option.all_some] at one
  intro r i s eq
  have at_ := List.all_eq_true.1 one r.length (List.mem_range.2 (by rw [eq]; simp))
  rw [eq, List.take_left] at at_
  exact beq_iff_eq.1 at_

/-- What the check of the tags says of a path in the two contents of a root. -/
theorem tags_alike (laws : StateLaws σ) (cover : CoversUnder σ S a v) (ver : S.rootVer root = some ev) {g : Held}
    (alike : tagsAlike σ S v a root (some g) = true) {p : Place} (mem : p ∈ heldPlaces g) {q : Path}
    (lands : LandsFrom (S.projectionOf root) (v.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ v S))) p q) :
    TagsAgree [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a root)] q := by
  cases formal : S.formal? root with
  | none =>
    refine .same (c := ownedOf (rootContent S a root)) (fun d hd => ?_) q
    rcases List.mem_cons.1 hd with eq | hd
    · exact eq.trans (ordinary_content cover ver formal)
    · exact List.mem_singleton.1 hd
  | some d =>
    exact (TagsAgree.same (c := ownedOf (rootContent S a root)) (fun d hd => List.mem_singleton.1 hd) q).cons
      List.mem_cons_self (tags_kept laws cover ver formal alike mem lands)

theorem slotsPresent_of_store (cover : CoversUnder σ S a v) (caps : Captured S v a)
    {base : RunBase} {es : List Place} {ty : σ.Ty}
    (physical : ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      Stands (ownedAt a.store base.toPlace) (σ.toRelSetting.slotPath ty k))
    (older : ∀ d, S.formal? root = some d → ∀ x, S.rootVer root = some x → ∀ q,
      LandsFrom (S.projectionOf root) (v.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ v S))) base.toPlace q →
      ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      ∀ y, contentValue (evalAll σ v S) x = some y →
        Stands (y.at? q) (σ.toRelSetting.slotPath ty k))
    (tags : ∀ x, S.rootVer root = some x → ∀ q,
      LandsFrom (S.projectionOf root) (v.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ v S))) base.toPlace q →
      ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
        TagsAgree [contentValue (evalAll σ v S) x, ownedOf (rootContent S a root)]
          (q ++ σ.toRelSetting.slotPath ty k)) :
    SlotsPresent S v a root base es ty := by
  intro x ver q lands k mem
  refine ⟨tags x ver q lands k mem, fun y hy => ?_⟩
  have store : some y = ownedOf (rootContent S a root) → Stands (y.at? q) (σ.toRelSetting.slotPath ty k) := by
    intro same
    have h := landed_content lands a.store
    rw [← root_storeView cover caps ver, ← same, Option.bind_some] at h
    rw [h]
    exact physical k mem
  rcases List.mem_cons.1 hy with now | actual
  · cases formal : S.formal? root with
    | none => exact store (now.trans (ordinary_content cover ver formal))
    | some d => exact older d formal x ver q lands k mem y now.symm
  · exact store (List.mem_singleton.1 actual)

end Kernel.DescribeProof.SavedPlaces
