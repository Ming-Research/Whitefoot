import Fixtures.ChapterSetting
import Whitefoot.ChapterSettingProof.OwnTypes

/-! # The domain of the type correspondence [TYPE-8, TYPE-12] -/

namespace ChapterSettingCases

open Kernel

/-- A run may be a referent, but cannot itself occupy an array slot. -/
def nestedRun : Ty := Ty.prelude "Array" [.run false Ty.u8] [.lit 1]

example : input.cells.rangeElem? nestedRun = some (.run false Ty.u8) := rfl
example : input.element (.owned nestedRun) = none := rfl

example (sp : SourceStateParams input.chapterSetting) :
    ¬ TypesMatch sp input.cells MT.ownedTy? := by
  intro matchTypes
  have impossible := matchTypes.ranges (.owned nestedRun) nestedRun (.run false Ty.u8) rfl rfl
  exact Bool.noConfusion (show false = true from impossible)

open ChapterInput (ownType)

#guard (ownType (.owned nestedRun)).isNone
example : ownType (.owned (.run false Ty.u8)) = some (.run false Ty.u8) := rfl

/-- The offset in an entries selection names the option, including an absent key. -/
example : input.cells.elem (Ty.entries Ty.u8) = some (Ty.option Ty.u8) := rfl
example : input.cells.entryView (Ty.entries Ty.u8) = some (Ty.option Ty.u8) := rfl
example : input.cells.rangeElem? (Ty.entries Ty.u8) = some (Ty.option Ty.u8) := rfl
example : input.element (.owned (Ty.entries Ty.u8)) = some (.owned (Ty.option Ty.u8)) := rfl
example : ownType (.owned (Ty.entries Ty.u8)) = some (Ty.entries Ty.u8) := rfl

private theorem fields : ChapterInput.FieldsRunFree input.inv := by
  have all : input.inv.decls.all (fun q => q.2.allFields.all fun f =>
      ChapterInput.runFree f.ty) = true := by rfl
  intro id d hd f hf
  exact List.all_eq_true.mp (List.all_eq_true.mp all _ hd) _ hf

example (sp : SourceStateParams input.chapterSetting) :
    TypesMatch { sp with stateOf := input.stateOf } input.cells ownType :=
  ChapterInput.typesMatch fields (fun _ => rfl)

example (sp : SourceStateParams input.chapterSetting) :
    ¬ TypesMatch { sp with stateOf := fun _ => some (.owned Ty.u8) } input.cells ownType := by
  intro agree
  obtain ⟨_, _, bad⟩ := agree.states (.owned Ty.u8) (.owned Ty.u8) Ty.u8 rfl rfl
  cases bad

local instance : DecidableEq Ty := Ty.decEq

/-- The same element type does not turn an ordinary range into a keyed selection. -/
example (p : RPlace Ty) (range : p.formsRange = true) :
    let base := Ty.prelude "Array" [Ty.option Ty.u8] [.lit 1]
    tyAgrees input.cells p base (.run false (Ty.option Ty.u8)) = true ∧
      tyAgrees input.cells p base (Ty.entries Ty.u8) = false := by
  simp only [tyAgrees, range, ↓reduceIte]
  exact ⟨rfl, rfl⟩

#guard startValue input.cells [] (fun _ => Ty.u8) Ty.u8 (byte 4)
#guard typedHeld input.chapterSetting (.owned (byte 4)) (.owned Ty.u8)
#guard !startValue input.cells [] (fun _ => Ty.u8) Ty.u8 (.int 16 false 256)
#guard !typedHeld input.chapterSetting (.owned (.int 16 false 256)) (.owned Ty.u8)

end ChapterSettingCases
