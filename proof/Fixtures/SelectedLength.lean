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

/-- L4 locates the length even for an empty selection. A second key set
of equal size gives the same number place with different dependencies. -/
private def wordAgrees (ks : Prelude.KeySet) : Bool :=
  let n := ks.keys.length
  let q := m.below [Layout.lengths, n]
  let sel := Sel.entries m ks
  let root := fun r => if r == m.root then some table else none
  let word := selStep cells (fun _ => 0) store sel (.measure Layout.len)
  cells.entryView view == some (Ty.option Ty.u8) &&
    RowEdit.selectionTyped cells store root view sel &&
    RowEdit.lengthPlace cells store root q &&
    word.map (·.capture [first]) == some (.ref q [first]) &&
    word.map (·.capture [other]) == some (.ref q [other]) &&
    store.get? q == some (.owned (.int 64 false n))

private def sets : List Prelude.KeySet := [{}, MapMeasures.oneKey, MapMeasures.twoKeys]
#guard sets.all wordAgrees

/-- The state must find the same place using the declared type. A run of
ordinary elements has no such place. -/
private def lengthAt (ks : Prelude.KeySet) : Bool :=
  let sel := Sel.entries m ks
  let locate := selectedPlace setting store (fun _ => none)
  locate (.owned view) (sel.capture [first]) [.field "len"] ==
    some (m.below [Layout.lengths, ks.keys.length]) &&
    (locate (.owned (.run false (Ty.option Ty.u8))) (.range m.run sel.places []) [.field "len"]).isNone

#guard sets.all lengthAt

end Numbers

def text : String :=
  "fn walk(m: &ConcurrentHashMap<u8>, first: &KeySet) -> result: u64 reads(m), reads(first) {\n" ++
  "  let before = &m^[first^];\n  let length = &before^.len;\n  return length^;\n}\n"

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
  -- This stand-in tests the old offset restriction alone. The typed
  -- Entries case above checks the actual address.
  let sig := { sigOf [(r, T.ref (.projection u64), true)] with ranges := [(r, .run)] }
  let st := entryRoots cx sig
  let after := st.perform (.read x b [])
  guard ((Act.read x b [] : Act cx).formedIn st && (after.targetsOf after.nodes.length y).any (·.capture.isRun))
  return (result.root? (.binding act "result") == some expected,
    (Act.refPart n y [.field "len"] ty : Act cx).formedIn after)

#guard observed == some (true, true)

end SelectedLength
