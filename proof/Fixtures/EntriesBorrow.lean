import Fixtures.ChapterSetting
import Fixtures.RowActsInstances
import Fixtures.MapMeasures

/-! The selected entries are supplied at entry. Only their length is observed [PRE-1, MSR-1]. -/

namespace EntriesBorrow

open Kernel Fixture

private def setting : StateSetting :=
  { ChapterSettingCases.input.chapterSetting with
    rowPaths := fun _ _ => [{ path := [], selection := .measure "len" }] }

private def text : String :=
  "fn walk(before: &Entries<u8>) -> result: u64 reads(before.len) {\n" ++
  "  let length = &before^.len;\n  return length^;\n}\n"

/-- Compare the row with the map's number word and check the generated acts
at the declared entry type, both with and without a known referent root. -/
private def observed (known : Bool) : Option (Bool × Bool × Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let src := readSource tree
  let f ← src.fn? "walk"
  let (_, e) ← (typedExprs f).find? fun x => x.1 == [0] && (borrowedOutright x.2).isSome
  let [atom] := e.kids | none
  let names := scopeAt f [0]
  let r ← names.lookup "before"
  let prm : RowParams := { Fixture.params with measure := fun _ _ => some .entries }
  let rd : ActReads setting :=
    { names, referent := if known then referentAt f [0] else fun _ => none,
      place := if known then referentPlaceAt f [0] else fun _ => none,
      litTy := fun _ => none, exprTy := fun _ => some (.ref (.one Ty.u64)), measure := measured? prm src }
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
  let sig : EntrySig setting :=
    { fn := "walk", params := [(r, .ref (.one (Ty.prelude "Entries" [Ty.u8])), true)], ranges := [(r, .run)],
      contract := { params := [r], result := "result", requires := [], ensures := [] }, ctx := {} }
  return (result.root? (.binding act "result") == some expected, sig.formed,
    (stateAtEntry setting sig).actsFormed acts)

#eval OwnFixture.expectEq "known Entries length (row, entry, acts)"
  (observed true) (some (true, true, true))
#eval OwnFixture.expectEq "indirect Entries length (row, entry, acts)"
  (observed false) (some (true, true, true))

end EntriesBorrow
