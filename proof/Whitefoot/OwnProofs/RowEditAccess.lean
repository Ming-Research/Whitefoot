import Whitefoot.OwnProofs.RowComparison
import Whitefoot.OwnProofs.RowPrefixPositions

/-! # Part L4, block D, part 5c4d. The checks for one edit -/

namespace Kernel.RowEditAccess

variable {Ty : Type} [DecidableEq Ty]

/-- A valid holder carried through invalidation passed the test at
every one of its possible locations. -/
private theorem invalidate_survives (c : Ctx Ty) (a : AState Ty)
    (e : InvEv (Loc Ty) String) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.invalidate c e why).holders) :
    h ∈ a.holders ∧ ∀ l ∈ h.targets, invalidates (staticRel c) e l = false := by
  change h ∈ a.holders.map (fun old =>
    if old.invalid.isNone && old.targets.any (invalidates (staticRel c) e) then
      { old with invalid := some why } else old) at kept
  obtain ⟨old, mem, eq⟩ := List.mem_map.mp kept
  split at eq
  · have changed := congrArg Holder.invalid eq
    simp [valid] at changed
  · rename_i untouched
    subst old
    refine ⟨mem, fun l hl => ?_⟩
    cases hit : invalidates (staticRel c) e l with
    | false => rfl
    | true =>
      have any := List.any_eq_true.mpr ⟨l, hl, hit⟩
      simp [valid, any] at untouched

private theorem invalidations_survive {α : Type} (c : Ctx Ty) (a : AState Ty)
    (edits : List α) (event : α → InvEv (Loc Ty) String) (why : String)
    (h : Holder Ty) (valid : h.invalid = none)
    (kept : h ∈ (edits.foldl (fun st x => st.invalidate c (event x) why) a).holders) :
    h ∈ a.holders ∧ ∀ x ∈ edits, ∀ l ∈ h.targets, invalidates (staticRel c) (event x) l = false := by
  induction edits generalizing a with
  | nil => exact ⟨kept, by simp⟩
  | cons x xs ih =>
    obtain ⟨before, later⟩ := ih (a := a.invalidate c (event x) why) kept
    obtain ⟨mem, first⟩ := invalidate_survives c a (event x) why h valid before
    refine ⟨mem, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with eq | tail
    · subst y
      exact first
    · exact later y tail

theorem write_survives (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    (h : Holder Ty) (valid : h.invalid = none) (kept : h ∈ (writeEffect c a p).holders) :
    h ∈ a.holders ∧ (((c.body.placeTy c.tc p).map c.tc.primitive).getD false = false →
      ∀ w ∈ resolve a p, ∀ l ∈ h.targets, mayProperPrefix c.tc c.proves w l = false) := by
  unfold writeEffect at kept
  split at kept
  · rename_i primitive
    exact ⟨kept, fun structural => by simp [primitive] at structural⟩
  · obtain ⟨mem, later⟩ := invalidations_survive c a (resolve a p) InvEv.write _ h valid kept
    exact ⟨mem, fun _ => later⟩

theorem consume_survives (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    (h : Holder Ty) (valid : h.invalid = none) (kept : h ∈ (consumeEffect c a p).holders) :
    h ∈ a.holders ∧
      match ownRoot c p with
      | some x => ∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves (.path (wholeOf x)) l = false
      | none => ∀ w ∈ resolve a p, ∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves w l = false := by
  cases eq : ownRoot c p with
  | some x =>
    simp only [consumeEffect, eq] at kept
    exact invalidate_survives c a (.consume (.path (wholeOf x))) _ h valid kept
  | none =>
    simp only [consumeEffect, eq] at kept
    exact invalidations_survive c a (resolve a p) InvEv.consume _ h valid kept

/-- A pop ends every location into its filled slots, even if the
location captured an empty range. -/
theorem pop_survives (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (dest : String)
    (h : Holder Ty) (t : Ty) (valid : h.invalid = none)
    (checked : accessRejection c a p = none) (typed : c.body.placeTy c.tc p = some t)
    (kept : h ∈ (evStep c a (.pop p dest)).1.holders) :
    ∀ w ∈ resolve a p, ∀ l ∈ h.targets,
      atOrAbove l w = true ∨ overlapsLoc c.tc c.proves l (w.extend [.part t .filled]) = false := by
  simp only [evStep, popStep, checked, typed] at kept
  let window := endWindowRefs c a p t (fun _ _ => false)
  have written : h ∈ (writeEffect c window (wholeOf dest)).holders := kept
  have before := (write_survives c window (wholeOf dest) h valid written).1
  have survived := invalidations_survive c a (resolve a p)
    (fun w => .other fun l => intoWindow c t w l && !(false : Bool)) _ h valid before
  intro w hw l hl
  have test := survived.2 w hw l hl
  cases above : atOrAbove l w with
  | true => exact Or.inl rfl
  | false => exact Or.inr (by simpa [invalidates, intoWindow, above] using test)

end Kernel.RowEditAccess
