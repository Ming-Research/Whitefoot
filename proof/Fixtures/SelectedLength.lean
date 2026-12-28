import Fixtures.MapMeasures
import Fixtures.ChapterSetting
import Fixtures.RowActsInstances
import Whitefoot.StateReadingProof

/-! Selection and borrowing in the opening of the entries length loop [PRE-1, MSR-1]. -/

namespace SelectedLength

open Kernel Fixture StateCounter RelProbe

namespace Numbers

local instance : DecidableEq Ty := Ty.decEq

private def m := Place.binding ([], 0) "m"
private def first := Place.binding ([], 0) "first"
private def other := Place.binding ([], 0) "other"
private def table := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def view := Ty.prelude "Entries" [Ty.u8]
private def cells := ChapterSettingCases.input.cells
private def setting := ChapterSettingCases.input.chapterSetting
private def store : Store := { acts := [([], 0)], roots := [(m.root, .owned (.emptyMap 0))] }

/-- Compare the word of the typed map with the version of the map and
with the private version of an Entries parameter. -/
private def coordinates (ks : Prelude.KeySet) : List Bool :=
  let n := ks.keys.length
  let q := m.below [Layout.lengths, n]
  let sel := Sel.entries m ks
  let h := sel.capture [first]
  let number := Held.owned (.int 64 false n)
  let root := fun r => if r == m.root then some table else none
  let raw : RangeSource := ⟨"m", "r", none⟩
  let projected : RangeSource := ⟨"es", "r", some "es"⟩
  let saved : RefTarget := { cond := [], root := "es", ver := "v", path := [],
                             capture := .saved none, projection := some "es" }
  let word := selStep cells (fun _ => 0) store sel (.measure Layout.len)
  [cells.entryView view == some (Ty.option Ty.u8),
   RowEdit.selectionTyped cells store root view sel,
   RowEdit.lengthPlace cells store root q,
   (word.map (·.capture [first])) == some (.ref q [first]),
   (word.map (·.capture [other])) != some (.ref q [first]),
   store.get? q == some number,
   ((raw.versionPath (some m) none q).bind (Owned.emptyMap 0).at?).map Held.owned == some number,
   (Owned.emptyMap 0).partAt [Layout.lengths, n],
   (projected.versionPath (some m) (some h) q).isSome,
   saved.leadsTo setting (fun _ => none) (some m) (some h) (some (.owned view)) q,
   (setting.element (.owned view)).isSome,
   (selectedPlace setting store (fun _ => none) (.owned view) h [.field "len"]) == some q]

#eval OwnFixture.expectEq "empty, one and two selected entries: physical word and symbolic paths"
  ([{}, MapMeasures.oneKey, MapMeasures.twoKeys].map coordinates) (List.replicate 3 (List.replicate 12 true))

end Numbers

def text : String :=
  "fn walk(m: &ConcurrentHashMap<u8>, first: &KeySet) -> result: u64 reads(m), reads(first) {\n" ++
  "  let before = &m^[first^];\n  let length = &before^.len;\n  return length^;\n}\n"

def firstPath : Option (List String) := do
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let f ← (readSource tree).fn? "walk"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [0] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  let rd : ActReads ChapterSettingCases.σ :=
    { names := scopeAt f [0], referent := referentAt f [0], place := referentPlaceAt f [0],
      litTy := fun _ => none, exprTy := fun _ => some (.ref (.one (Ty.prelude "Entries" [Ty.u8]))),
      measure := fun _ => none }
  let (acts, _) ← atomActs rd "before" 60 atom
  return acts.map fun a => match a with
    | .read _ x [] => "binding " ++ x
    | .read _ x _ => "part " ++ x
    | .readThrough .. => "through"
    | .form _ _ [.index _] .. => "indexed place"
    | .refPart _ _ [.index _] .. => "indexed part"
    | _ => "other"

#eval OwnFixture.expectEq "first borrow, generated acts" firstPath (some ["selection"])

def selection : String := Id.run do
  let .derived tree _ := judgeRecord .source (bytesOf text) | return "parse"
  let src := readSource tree
  let some f := src.fn? "walk" | return "function"
  let some (_, e) := (typedExprs f).find? fun x => x.1 == [0] && (borrowedOutright x.2).isSome
    | return "borrow"
  let [atom] := e.kids | return "atom"
  let act : ActId := ([], 0)
  let table := Place.binding act "table"
  let keys := Place.binding act "keys"
  let store : Store := { acts := [act], roots := [(table.root, .owned (.emptyMap 0)),
    (keys.root, .owned MapMeasures.twoKeys.owned), (.binding act "m", .ref table),
    (.binding act "first", .ref keys)] }
  let row : Row Unit := withAtom Fixture.params src act (scopeAt f [0]) 60 atom fun h =>
    .write (.binding act "result") h (.finish (.goto ()))
  match execRow {} row store [] with
  | .stuck why => return why
  | .ok result _ _ =>
    let expected := Held.range table.keyedBase [table.entry [], table.entry [0, 255]] [keys]
    return if result.root? (.binding act "result") == some expected then "selected" else "wrong selection"

#eval OwnFixture.expectEq "selection by a KeySet place" selection "selected"

def observed : Option (Bool × Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let src := readSource tree
  let f ← src.fn? "walk"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [1] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  let names := scopeAt f [1]
  let r ← names.lookup "before"
  let prm : RowParams := { Fixture.params with measure := fun _ _ => some .entries }
  let rd : ActReads cx :=
    { names, referent := referentAt f [1], place := referentPlaceAt f [1],
      litTy := fun _ => none, exprTy := fun _ => some (T.ref u64), measure := measured? prm src }
  let act : ActId := ([], 0)
  let table := Place.binding act "table"
  let keys := Place.binding act "keys"
  let selection := Held.range table.keyedBase [table.entry [], table.entry [0, 255]] [keys]
  let store : Store := { acts := [act], roots := [(table.root, .owned (.emptyMap 0)),
    (keys.root, .owned MapMeasures.twoKeys.owned), (.binding act r, selection)] }
  let row : Row Unit := withAtom prm src act names 60 atom fun h =>
    .write (.binding act "result") h (.finish (.goto ()))
  let .ok result _ _ := execRow {} row store [] | none
  let expected := Held.ref (table.below [Layout.lengths, 2]) [keys]
  let (acts, _) ← atomActs rd "length" 60 atom
  let [.read x b [], .refPart n y [.field "len"] ty] := acts | none
  guard (b == r && x == y)
  -- Give the binding a run target. The offset requirement proved above
  -- is independent of the element type and how the binding got that run.
  let sig := { sigOf [(r, T.ref (.projection u64), true)] with ranges := [(r, .run)] }
  let st := entryRoots cx sig
  let after := st.perform (.read x b [])
  guard ((Act.read x b [] : Act cx).formedIn st && (after.targetsOf after.nodes.length y).any (·.capture.isRun))
  return (result.root? (.binding act "result") == some expected,
    (Act.refPart n y [.field "len"] ty : Act cx).formedIn after)

#guard observed == some (true, true)

end SelectedLength
