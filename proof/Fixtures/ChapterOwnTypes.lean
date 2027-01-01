import Fixtures.ChapterSetting
import Whitefoot.ChapterSettingProof.OwnPlaces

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

/-- One captured KeySet operand cannot double as an integer offset. -/
private def indexWith (t : Ty) : Bool :=
  let src : RPlace Ty := ⟨.binding "r", [.deref]⟩
  let b : Body Ty := { params := [("r", t, .ref)], offsets := #[some (src, .bare)] }
  let array := Ty.prelude "Array" [Ty.u8] [.lit 4]
  keysTyped input.cells b ⟨.binding "a", [.index array (.at 0)]⟩

#guard indexWith Ty.u64
#guard !indexWith (Ty.prelude "KeySet")

/-- Selecting by a key set passes Entries, even when an ordinary run
would have exactly the same element type. -/
example (i : Sym) :
    let p : RPlace Ty := ⟨.binding "m", [.deref, .keys i]⟩
    let base := Ty.prelude "ConcurrentHashMap" [Ty.u8]
    tyAgrees input.cells p base (Ty.entries Ty.u8) = true ∧
      tyAgrees input.cells p base (.run false (Ty.option Ty.u8)) = false ∧
      tyAgrees input.cells p base base = false := by
  exact ⟨rfl, rfl, rfl⟩

#guard startValue input.cells [] (fun _ => Ty.u8) Ty.u8 (byte 4)
#guard typedHeld input.chapterSetting (.owned (byte 4)) (.owned Ty.u8)
#guard !startValue input.cells [] (fun _ => Ty.u8) Ty.u8 (.int 16 false 256)
#guard !typedHeld input.chapterSetting (.owned (.int 16 false 256)) (.owned Ty.u8)

private def entriesBody : Body Ty := { params := [("e", Ty.entries Ty.u8, .own)] }

private def coversBindings (place : Ty → Prop) : Prop :=
  ∀ x t, entriesBody.decl? x = some (t, .own) → place t

private def excludesViews (t : Ty) : Prop :=
  ∀ u, ChapterInput.PartType input.cells t u →
    partMode u = some (.owned u) ∧ input.cells.entryView u = none

example : ¬ coversBindings excludesViews := by
  intro cover
  have impossible := (cover "e" (Ty.entries Ty.u8) rfl _ (.here _)).2
  cases impossible

private theorem entriesFree {x : String} {t : Ty} (decl : entriesBody.decl? x = some (t, .own)) :
    ChapterInput.runFree t = true := by
  obtain ⟨q, found, eq⟩ := Option.map_eq_some_iff.mp decl
  have mem := List.mem_of_find?_eq_some found
  change q ∈ [("e", Ty.entries Ty.u8, BindMode.own)] at mem
  cases List.mem_singleton.mp mem
  cases eq
  rfl

example : coversBindings (fun t => ∃ u, input.placeTy u = some t) := by
  intro x t decl
  exact ⟨_, ChapterInput.placeTy_owned (ChapterInput.placeable_of_runFree fields (entriesFree decl))⟩

/-- A run can be a referent without being the type of a stored value. -/
example : ¬ ∃ u, input.placeTy u = some (.run false Ty.u8) := by
  rintro ⟨u, found⟩
  have impossible := (ChapterInput.placeTy_spec found).2 _ (.here _)
  cases impossible

end ChapterSettingCases
