import Fixtures.ChapterSetting
import Whitefoot.OwnTypes
import Whitefoot.Realizes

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

private def candidate := MT.ownedTy?

#guard (candidate (.owned nestedRun)).isNone
example : candidate (.owned (.run false Ty.u8)) = some (.run false Ty.u8) := rfl

/-- The offset in an entries selection names the option, including an absent key. -/
example : input.cells.elem (Ty.entries Ty.u8) = some (Ty.option Ty.u8) := rfl
example : input.cells.entryView (Ty.entries Ty.u8) = some (Ty.option Ty.u8) := rfl
example : input.cells.rangeElem? (Ty.entries Ty.u8) = some (Ty.option Ty.u8) := rfl
example : input.element (.owned (Ty.entries Ty.u8)) = some (.owned (Ty.option Ty.u8)) := rfl
example : candidate (.owned (Ty.entries Ty.u8)) = some (Ty.entries Ty.u8) := rfl

end ChapterSettingCases
