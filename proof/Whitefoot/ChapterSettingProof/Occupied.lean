import Whitefoot.ChapterSettingProof.OwnSteps
import Whitefoot.DescribeProof.WaysKept.ContainerTypes

/-! # Reading and replacing occupied parts of a typed value -/

namespace Kernel.ChapterInput

open DescribeProof.ReferencesSelect

variable {I : ChapterInput}

/-- A value and the steps actually taken through it exclude runs. No
assumption about an inactive payload is needed. -/
def valueTy (m : MT) := if m.isRun then none else m.ownedTy?

theorem valueTy_spec (m : MT) (t : Ty) (h : valueTy m = some t) :
    m = .owned t ∧ m.isRun = false := by
  unfold valueTy at h
  split at h
  · cases h
  · rename_i no
    refine ⟨?_, Bool.eq_false_iff.mpr no⟩
    cases m <;> cases h
    rfl

theorem valueSteps (plain : StructsPlain I) : StepsWithin I.chapterSetting I.cells valueTy := by
  apply stepsWithinMap plain valueTy valueTy_spec
  intro s v _ _ mode
  unfold valueTy
  rw [(partMode_some mode).2]
  rfl

private theorem value_root {ty : MT} {w : Owned} (h : I.typed w ty = true) :
    ∃ s, valueTy ty = some s ∧ fitsTy I.cells s w = true := by
  have no := typed_no_run h
  cases ty with
  | owned s => exact ⟨s, by unfold valueTy; rw [no]; rfl, h⟩
  | _ => cases h

theorem occupied (plain : StructsPlain I) {ty el : MT} {w c : Owned} {q : Path}
    (typed : I.typed w ty = true) (way : TypeLeads I.chapterSetting (tagsIn w) ty q el)
    (found : w.at? q = some c) : I.typed c el = true := by
  obtain ⟨s, known, fit⟩ := value_root typed
  obtain ⟨v, n, last, shape⟩ := WaysKept.led_fits (valueSteps plain) cells_lawful way known
    (m := w.size + 1) fit found
  rw [(valueTy_spec _ _ last).1]
  exact FitEdit.fits_fuel (tc := I.cells) (t := v) (v := c) ⟨n, shape⟩ (Nat.lt_succ_self _)

theorem replaced (plain : StructsPlain I) (a x y : Owned) (ty el : MT) (path : Path)
    (typed : I.typed a ty = true) (way : TypeLeads I.chapterSetting (tagsIn a) ty path el)
    (there : (a.at? path).isSome = true) (new : I.typed x el = true)
    (edit : a.setAt path (some x) = some y) : I.typed y ty = true := by
  obtain ⟨s, known, fit⟩ := value_root typed
  obtain ⟨c, found⟩ := Option.isSome_iff_exists.mp there
  let r : Root := .constant ""
  let st := ({} : Store).setRoot r (some (.owned a))
  let b : Place := ⟨r, []⟩
  let after := st.setRoot r (some (.owned y))
  have here : st.get? b = some (.owned a) := Store.root?_setRoot_self _ _ _
  have top : RowEdit.addressTy I.cells st (fun _ => some s) b = some s := rfl
  have whole : holdsFitExcept I.cells st s b [] = true := FitEdit.fit_of_get (m := a.size + 1) here fit
  have got : st.get? (b.below path) = some (.owned c) := by
    rw [ov_get_path here, found]
    rfl
  have tags : tagsIn a = tagsAt st b := (tagsAt_owned (by unfold ownedAt; rw [here])).symm
  obtain ⟨v, last, addr⟩ := WaysKept.led_address (valueSteps plain) cells_lawful top whole way
    tags known top (ov_covers_refl b) ⟨c, got⟩
  have put : st.put (b.below path) (some (.owned x)) = some after := by
    have root : st.root? r = some (.owned a) := here
    cases path with
    | nil =>
      obtain rfl := Option.some.inj (show some x = some y from edit)
      rfl
    | cons i p => simp [Store.put, Place.below, b, root, edit, after]
  rw [(valueTy_spec _ _ last).1] at new
  have kept := (FitEdit.put_fit cells_lawful put whole top addr ⟨c, got⟩
    (m := x.size + 1) new (fun _ => Nat.zero_le _)).1
  have read : after.get? b = some (.owned y) := Store.root?_setRoot_self _ _ _
  unfold holdsFitExcept at kept
  rw [read] at kept
  rw [(valueTy_spec _ _ known).1]
  exact kept

end Kernel.ChapterInput
