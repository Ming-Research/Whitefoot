import Fixtures.ChapterInput

/-! Check the machine and version addresses independently of the proofs
about writes and header overlays. -/

namespace SelectionLoop.Addresses

open Kernel

/-- Both keys are absent. Their order in the capture differs from
their order by slot number. The map itself has no integer index. -/
def table : Place := .binding ([], 0) "table"

def selectedAddress (keys : Prelude.KeySet) (i : Int) : Option (Place × Path) :=
  let src : RangeSource := ⟨"table", "picked", none, []⟩
  let view : MT := .ref (.one (Ty.prelude "Entries" [Ty.u8]))
  src.address ChapterSettingCases.input.chapterSetting (fun _ => some i) (some table) none
    (some ((Sel.entries table keys).capture [])) (some view) (some (.emptyMap 0)) [.index "i"]

private def ordered : Prelude.KeySet := ⟨2, 17, [[97], []]⟩

example : selectedAddress ordered 0 = some (table.entry [97], [Layout.slots, Sparse.index [97]]) := by rfl
example : selectedAddress ordered 1 = some (table.entry [], [Layout.slots, Sparse.index []]) := by rfl
example : selectedAddress ordered 2 = none := by rfl
example : selectedAddress ordered (-1) = none := by rfl
example : selectedAddress {} 0 = none := by rfl

private def selectedWithin (h : Held) (t : Ty := Ty.u8) : Bool :=
  let loc : HeaderLoc := { root := "table", steps := [.run .entries], mode := some .run }
  let src : RangeSource := ⟨"table", "picked", none, [loc]⟩
  let view : MT := .ref (.one (Ty.prelude "Entries" [t]))
  src.within ChapterSettingCases.input.chapterSetting (some table) none (some h) (some view)
    (some (.owned (Ty.prelude "ConcurrentHashMap" [Ty.u8]))) (some (.emptyMap 0))

example : selectedWithin ((Sel.entries table ordered).capture []) = true := by rfl
example : selectedWithin ((Sel.entries table {}).capture []) = true := by rfl
example : selectedWithin ((Sel.entries table ordered).capture []) Ty.u64 = false := by rfl
example : selectedWithin (.range table.keyedBase [table.entry [], table] []) = false := by rfl
example : selectedWithin ((Sel.entries (.binding ([], 0) "other") ordered).capture []) = false := by rfl

/-- Isolate the second address check from the formation of a reference.
The same capture is used for the machine selector and the version. -/
private def addressChecks (keys : Prelude.KeySet) (i : Nat) (key : Prelude.MapKey) : List Bool :=
  let σ := ChapterSettingCases.input.chapterSetting
  let view := Ty.prelude "Entries" [Ty.u8]
  let map := Ty.prelude "ConcurrentHashMap" [Ty.u8]
  let st : State σ := { roots := [("table", "m")], nodes := [
    ⟨"i", .val (.lit (.int 64 false i)), .owned Ty.u64⟩,
    ⟨"picked", .val .own, .ref (.one view)⟩, ⟨"m", .ver .base, .owned map⟩] }
  let cap := (Sel.entries table keys).capture []
  let v : SValuation := {
    base := fun _ => some (.emptyMap 0)
    own := fun _ => some cap
    place := fun _ => some table
    took := fun _ => none }
  let src := st.rangeSource "table" "picked"
  let memo := evalAll σ v st
  let path := [SStep.index "i"]
  let expected := table.entry key
  let target : RefTarget := {
    root := "table", ver := "m", path := [], cond := []
    capture := .entries "m" "keys" }
  let store : Store := { roots := [(table.root, .owned (.emptyMap 0))] }
  [selectedPlace σ store (contentIndex memo) (.owned view) cap path == some expected,
   selectedAddress keys i == some (expected, expected.path),
   selectedWithin cap,
   rangeAddress σ st v src path == some (expected, expected.path),
   throughPlace σ st v store "picked" target path == some expected]

private def checkAddress (keys : Prelude.KeySet) (i : Nat) (key : Prelude.MapKey)
    (expected : List Bool) : IO Unit := do
  let actual := addressChecks keys i key
  unless actual == expected do
    throw (IO.userError s!"index {i}, key {repr key}: {actual}, expected {expected}")

#eval checkAddress ordered 0 [97] [true, true, true, true, true]
#eval checkAddress ordered 1 [] [true, true, true, true, true]
#eval checkAddress ordered 0 [] [false, false, true, false, false]
#eval checkAddress ordered 2 [] [false, false, true, false, false]
#eval checkAddress {} 0 [] [false, false, true, false, false]

/-- A sparse number table beside the slots cannot supply an entry.
Nor can an ordinary reference or a different member of the capture. -/
private def entryCheck (h : Held) (q : Path) : Bool :=
  let src : RangeSource := ⟨"table", "picked", none, []⟩
  let view : MT := .ref (.one (Ty.prelude "Entries" [Ty.u8]))
  src.entryPart ChapterSettingCases.input.chapterSetting (fun _ => some 0)
    (some table) none (some h) (some view) [.index "i"] (.emptyMap 0) q

#eval show IO Unit from do
  let first := table.entry [97]
  let other := table.entry []
  let number := table.below [Layout.slots + 1, Sparse.index [97]]
  let cap := (Sel.entries table ordered).capture []
  let checks := [entryCheck cap first.path, entryCheck cap other.path,
    entryCheck (.ref first []) first.path,
    entryCheck (.range table.keyedBase [number] []) number.path]
  unless checks == [true, false, false, false] do
    throw (IO.userError s!"entry slot checks: {checks}")

/-- A write to the wrong physical key or the parallel table of numbers
cannot establish that the version accepts the replacement. -/
#eval show IO Unit from do
  let w := Owned.emptyMap 0
  let store : Store := { roots := [(table.root, .owned w)] }
  let p := table.entry [97]
  let number := table.below [Layout.slots + 1, Sparse.index [97]]
  let checks := [slotBacked (some w) store p p.path,
    slotBacked (some w) store (table.entry []) p.path,
    slotBacked (some w) store number p.path]
  unless checks == [true, false, false] do
    throw (IO.userError s!"backing slots: {checks}")

end SelectionLoop.Addresses
