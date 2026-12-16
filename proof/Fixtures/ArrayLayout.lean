import Fixtures.OwnershipCases
import Fixtures.SourceStates
import Fixtures.States

/-!
# Element selection across the machine, relations and states

TYPE-12 and OP-4 select the element at a logical offset. Use values
distinct from every descriptor word and a length unlike the number of
parts of a storage value. The producer and reader come from different
chapters so that two matching mistakes cannot pass the check.
-/

namespace ArrayLayoutProbe

open Kernel Fixture

def act : ActId := ([], 0)
def base := Place.binding act "a"
def words := OwnFixture.storage 2 2 0 [some (u64V 7), some (u64V 9)]
def store : Store :=
  (({} : Store).beginActivation act).setRoot base.root (some (.owned words))

#guard fitsTy OwnFixture.cells "Array<u64>" words
#guard (slotPlaces (OwnFixture.cells.subscript "Array<u64>") base 0 2 [1]).any fun p =>
  sameHeld (store.get? p) (some (.owned (u64V 9)))

-- The prelude's result is also a value the ownership chapter can read.
#guard (operation "array_filled" ["u64", "2"] [u64V 7]).toOption.any fun w =>
  fitsTy OwnFixture.cells "Array<u64>" w &&
    w.same (OwnFixture.storage 2 2 0 [some (u64V 7), some (u64V 7)])

def arrival : ArrivalAt sourceStateSetting :=
  { store, entry := store, history := (), place := fun r => if r == "a" then some base else none,
    took := fun _ => none }

def witness : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := arrival.took, place := arrival.place }

def state : SrcState := ({} : SrcState).applyAll
  [.lit "data" words (Whitefoot.Ty.array .u64 2), .declare "a" "a" "data" "v",
   .lit "i" (u64V 1) (Whitefoot.Ty.int .u64), .read "x" "a" [.index "i"]]

def memo := evalAll sourceStateSetting witness state
def frame := frameOf sourceStateSetting state memo store store ()
def element (i : Int) := Term.index (.name "data") (.lit 64 false i)

#eval show IO Unit from do
  let x := evalInt fragmentSetting frame (element 1)
  unless x == some 9 do throw <| IO.userError s!"relation expected 9, got {x}"
#guard evalInt fragmentSetting frame (element 2) == none
#eval show IO Unit from do
  let x := contentIndex memo "x"
  unless x == some 9 do throw <| IO.userError s!"state expected 9, got {x}"

def problems (z : Int) : List String :=
  let st := state.addFact "value" [] (.rel (.cmp .eq (.name "x") (.lit 64 false z))) .branch
  (checkCovers sourceStateSetting st arrival witness (fun _ => "")).problems

#eval show IO Unit from do
  unless (problems 9).isEmpty do throw <| IO.userError s!"coverage failed: {problems 9}"
#guard (problems 2).any (·.startsWith "the fact value")

-- A write and a call's effect at that offset must select the same
-- machine place, preserving the descriptor and the other element.
def updated := state.applyAll
  [.lit "new" (u64V 8) (Whitefoot.Ty.int .u64), .write "a" [.index "i"] (.value "new") "v1"]

#guard (contentValue (evalAll sourceStateSetting witness updated) "v1").any fun w =>
  w.same (OwnFixture.storage 2 2 0 [some (u64V 7), some (u64V 8)])
#guard
  let region : RowRegion := { path := [.index "i"] }
  region.places sourceStateSetting (contentIndex memo) (Whitefoot.Ty.array .u64 2)
    (.ref base) (some words) == some [base.below [Layout.slots, 1]]

-- Stop the ownership case after a[1] := 8, before the read through p.
-- Here the outer part count happens to equal the array length.
def afterWrite := OwnFixture.checkRunUntil OwnFixture.contentWrite.low (· == (0, 3))

#guard afterWrite.findings.isEmpty && OwnFixture.stepsAt afterWrite.machine (· == (0, 3))
#guard sameHeld (afterWrite.machine.store.get? (base.below [Layout.slots, 1])) (some (.owned (u64V 8)))

def atWrite (z : Int) : List String :=
  let st := ({} : SrcState).applyAll
    [.lit "data" (OwnFixture.full [u64V 0, u64V 0, u64V 0, u64V 0]) (Whitefoot.Ty.array .u64 4),
     .declare "a" "a" "data" "v", .lit "i" (u64V 1) (Whitefoot.Ty.int .u64),
     .lit "new" (u64V 8) (Whitefoot.Ty.int .u64), .write "a" [.index "i"] (.value "new") "v1",
     .read "x" "a" [.index "i"]]
  let st := st.addFact "written" [] (.rel (.cmp .eq (.name "x") (.lit 64 false z))) .branch
  let a := { arrival with store := afterWrite.machine.store, entry := (Machine.start OwnFixture.contentWrite.low).store }
  (checkCovers sourceStateSetting st a witness (fun _ => "")).problems

#eval show IO Unit from do
  unless (atWrite 8).isEmpty do throw <| IO.userError s!"after the array write: {atWrite 8}"
#guard (atWrite 4).any (·.startsWith "the fact written")

-- STATE-5 lets any index change at a loop header, but only the
-- selected field of each element comes from the new version.
#guard
  let old := OwnFixture.full [RelProbe.pairV 1 2 3, RelProbe.pairV 4 5 6]
  let fresh := OwnFixture.full [RelProbe.pairV 7 8 9, RelProbe.pairV 10 11 12]
  let expected := OwnFixture.full [RelProbe.pairV 1 8 3, RelProbe.pairV 4 11 6]
  (overlay StateProbe.stSetting old fresh (RelProbe.T.arr .pair) [.index "i", .field "hi"]).same expected

-- Execute the parsed subscript on the window that place_back returns.
def readBack : Option Int := do
  let ty := Ty.prelude "Slots" [.int 64 false]
  let r ← winPlaceBack.eval Layouts.machine [ty, .int 64 false]
    [OwnFixture.storage 0 2 0 [none, none], u64V 7]
  let w ← r.windows.head?
  let src := "fn pick(a: Slots<u64, 2>) -> result: u64 pure {\n  let x = a[0_u64];\n  return x;\n}\n"
  let .derived t _ := judgeRecord .source (bytesOf src) | none
  let row := Code.rowAt (codeOf (readSource t)) { fn := "pick", pos := [0] } act
  let .ok s _ _ := execRow {} row (store.setRoot base.root (some (.owned w))) [] | none
  let some (.owned (.int 64 false x)) := s.get? (Place.binding act (binderName "x" [0])) | none
  return x

#eval show IO Unit from do
  unless readBack == some 7 do throw <| IO.userError s!"subscript expected 7, got {readBack}"

end ArrayLayoutProbe
