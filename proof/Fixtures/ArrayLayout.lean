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

-- CONST-2 gives a list and a STRING the same byte-array type.
-- Check each encoding against the actual slots, including both UTF-8 bytes.
def byteConst (cv : CValue) : Bool :=
  let ty := Ty.prelude "Array" [.int 8 false] [.lit 2]
  match evalCV (Inventory.of []) [] cv ty with
  | .ok w =>
    fitsTy OwnFixture.cells "Array<u8>" w &&
      w.at? [Layout.slots, 0] == some (.int 8 false 195) &&
      w.at? [Layout.slots, 1] == some (.int 8 false 169) &&
      (w.at? [Layout.slots, 2]).isNone
  | .error _ => false

#guard byteConst (.list [.num 195 (.int 8 false), .num 169 (.int 8 false)])
#guard byteConst (.str "é")

-- Type the actual machine values, independently of constant evaluation.
example : HasType (Inventory.of []) (Ty.prelude "Array" [.int 8 false] [.lit 1])
    (OwnFixture.storage 1 1 0 [some (.int 8 false 7)]) :=
  HasType.array (.int 8 false) 1 (.full (.int 8 false 7) .nil)
    (.cons _ _ _ _ (.int _ _ _ (by decide)) .nil)

example : HasType (Inventory.of []) (Ty.prelude "Array" [.int 8 false] [.lit 0])
    (OwnFixture.storage 0 0 0 []) :=
  HasType.array (.int 8 false) 0 .nil .nil

def selected (w : Owned) (n : Nat) (i : Int) : Option Path :=
  (walkPath sourceStateSetting (fun _ => some i) w (Whitefoot.Ty.array .u64 n)
    [.index "i"]).map Prod.fst

#guard srcTyped (OwnFixture.storage 0 0 0 []) (.array .u64 0)
#guard !srcTyped (.agg false 0 (Parts.ofList [some (u64V 7), some (u64V 9)])) (.array .u64 2)
#guard !srcTyped (OwnFixture.storage 1 1 0 [some (.int 8 false 7)]) (.array .u64 1)
#guard !srcTyped (OwnFixture.storage 1 2 0 [some (u64V 7)]) (.array .u64 1)
#guard (selected (OwnFixture.storage 0 0 0 []) 0 0).isNone
#guard (selected words 2 2).isNone && (selected words 2 (-1)).isNone
#guard selected (OwnFixture.storage 2 2 0 [none, some (u64V 9)]) 2 0 == some [Layout.slots, 0]
#guard (selected (.agg false 0 (.full (u64V 1) .nil)) 1 0).isNone

def nested (first : Option Owned) : Option Path :=
  (walkPath StateProbe.stSetting (fun _ => some 0) (OwnFixture.storage 1 1 0 [first])
    (RelProbe.T.arr .pair) [.index "i", .field "hi"]).map Prod.fst

#guard nested (some (RelProbe.pairV 3 7 9)) == some [Layout.slots, 0, 1]
#guard (nested none).isNone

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
  -- The read is one value with the one written there, by whose name the state holds it.
  let st := st.addFact "written" [] (.rel (.cmp .eq (.name (st.canon "x")) (.lit 64 false z))) .branch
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
  (headerOverlay StateProbe.stSetting false old fresh (RelProbe.T.arr .pair) [{ path := [.index "i", .field "hi"] }]).same expected

-- The same referent type enters the loop as a plain reference or a
-- captured range. In the latter case the capture reverses the two slots.
def headerFields (ranged : Bool) : Bool := Id.run do
  let fs := StateProbe.sig [("p", RelProbe.T.ref (.arr .pair), true)]
  let entering := entryRoots StateProbe.stSetting { fs with
    ranges := if ranged then [("p", .contiguous)] else [] }
  let loop : HeaderInfo := { name := "L", writes := [("p^", { path := [.index "i", .field "hi"] })] }
  let st := headerValues StateProbe.stSetting StateProbe.derives entering loop
  let held : Held := if ranged then
      .range base.run [base.below [Layout.slots, 1], base.below [Layout.slots, 0]]
    else .ref base
  let capture := fun a b =>
    captureContents (store.setRoot base.root (some (.owned (OwnFixture.full [a, b])))) held
  let some old := capture (RelProbe.pairV 1 2 3) (RelProbe.pairV 4 5 6) | return false
  let some fresh := capture (RelProbe.pairV 7 8 9) (RelProbe.pairV 10 11 12) | return false
  let v : SValuation := { witness with
    place := fun x => if x == "p^" then some base else none
    base := fun x => if x == entryVerName "p^" then some old else none
    own := fun x => [("L p^", Held.owned fresh), ("&p", held)].lookup x }
  let first := RelProbe.pairV 1 8 3
  let second := RelProbe.pairV 4 11 6
  let expected := if ranged then Owned.agg false 0 (.full second (.full first .nil))
    else OwnFixture.full [first, second]
  let values := evalAll StateProbe.stSetting v st
  return sameHeld (contentIn values "&p") (some held) &&
    (contentValue values "L p^").any (·.same expected)

#guard headerFields false
#guard headerFields true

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

-- The source step gets the cell for its base. The actual machine reads
-- the ring's two words in order, and no descriptors for direct indexing.
def selectionReads (ring : Bool) : Option (List Path) := do
  let name := if ring then "Ring" else "Slots"
  let ty := Ty.prelude name [.int 64 false]
  let op := if ring then winPlaceFront else winPlaceBack
  let r ← op.eval Layouts.machine [ty, .int 64 false]
    [OwnFixture.storage 1 2 0 [some (u64V 5), none], u64V 7]
  let w ← r.windows.head?
  let src := "fn pick(a: " ++ name ++ "<u64, 2>) -> result: u64 pure {\n  let x = a[0_u64];\n  return x;\n}\n"
  let .derived t _ := judgeRecord .source (bytesOf src) | none
  let prm := { Fixture.params with subscript := fun _ _ => some (OwnFixture.cells.subscript (name ++ "<u64>")) }
  let code := { codeOf (readSource t) with params := prm }
  let row := Code.rowAt code { fn := "pick", pos := [0] } act
  let .ok s es _ := execRow {} row (store.setRoot base.root (some (.owned w))) [] | none
  let x := Place.binding act (binderName "x" [0])
  guard (sameHeld (s.get? x) (some (.owned (u64V (if ring then 7 else 5)))))
  return ((RowEvent.accesses es).filter (·.kind == .read)).map (·.place.path)

#guard selectionReads false == some [[Layout.slots, 0]]
#guard selectionReads true == some [[Layout.head], [Layout.cap], [Layout.slots, 1]]

-- A caller with no subscript cell cannot choose a slot for this ring.
-- The two slots hold distinct values so a direct read is observable.
def missingCell : RowParams where
  operation := Fixture.operation
  callee := Fixture.callee
  release := fun _ _ _ => []
  step := fun _ _ => none
  outcome := Fixture.outcome
  copyResult := Fixture.copyResult

#eval show IO Unit from do
  let src := "fn pick(a: Ring<u64, 2>) -> result: u64 pure {\n  let x = a[0_u64];\n  return x;\n}\n"
  let .derived t _ := judgeRecord .source (bytesOf src) | throw <| IO.userError "pick did not parse"
  let code := { codeOf (readSource t) with params := missingCell }
  let row := Code.rowAt code { fn := "pick", pos := [0] } act
  let w := OwnFixture.storage 2 2 1 [some (u64V 5), some (u64V 7)]
  match execRow {} row (store.setRoot base.root (some (.owned w))) [] with
  | .stuck why =>
    unless why == "a subscript waits for part L4" do throw <| IO.userError why
  | .ok s _ _ =>
    let some (.owned (.int _ _ x)) := s.get? (Place.binding act (binderName "x" [0]))
      | throw <| IO.userError "subscript without a cell executed"
    throw <| IO.userError s!"subscript without a cell returned {x}"

namespace Nested

-- CONST-2 gives each inner array its own ordinary representation.
def bytes (x y : Int) : Owned :=
  OwnFixture.storage 2 2 0 [some (.int 8 false x), some (.int 8 false y)]

def table (last : Int) : Owned :=
  OwnFixture.storage 2 2 0 [some (bytes 11 12), some (bytes 195 last)]

#guard
  let byte := Ty.int 8 false
  let row := Ty.prelude "Array" [byte] [.lit 2]
  let cv := CValue.list [.list [.num 11 byte, .num 12 byte], .str "é"]
  (evalCV (Inventory.of []) [] cv (Ty.prelude "Array" [row] [.lit 2])).toOption.any
    (·.same (table 169))

-- A length of four cannot distinguish the old flat value from the four
-- outer parts of a machine array. Check the slots themselves [TYPE-12].
#guard !srcTyped (.agg false 0 (Parts.ofList [some (u64V 1), some (u64V 2),
  some (u64V 3), some (u64V 4)])) (.array .u64 4)
#guard !srcTyped (OwnFixture.storage 4 4 0 [some (u64V 1), some (u64V 2),
  some (u64V 3), some (.int 8 false 4)]) (.array .u64 4)

-- The first subscript uses the captured place. The second starts from
-- that place and selects a machine slot [REF-4, OP-4].
def capture := Held.range base.run [base.below [Layout.slots, 1], base.below [Layout.slots, 0]]

def atByte (last : Int) : Store :=
  (({} : Store).beginActivation act).setRoot base.root (some (.owned (table last)))

def readByte : Option (Int × List Path) := do
  let src := "fn pick(p: &[Array<u8, 2>]) -> result: u8 reads(p) {\n  let x = p^[0_u64][1_u64];\n  return x;\n}\n"
  let .derived t _ := judgeRecord .source (bytesOf src) | none
  let row := Code.rowAt (codeOf (readSource t)) { fn := "pick", pos := [0] } act
  let start := (atByte 169).setRoot (.binding act "p") (some capture)
  let .ok s es _ := execRow {} row start [] | none
  let some (.owned (.int 8 false x)) := s.get? (Place.binding act (binderName "x" [0])) | none
  let reads := (RowEvent.accesses es).filter fun e => e.kind == .read && e.place.root == base.root
  return (x, reads.map (·.place.path))

#guard readByte == some (169, [[Layout.slots, 1, Layout.slots, 1]])

/- Two parameters name the same rows. Each projection retains its own
selecting sets [PRE-1, REF-1], even when a slice is empty [REF-4]. -/
namespace Aliases

def left := [Place.binding act "outer", Place.binding act "left"]
def right := [Place.binding act "outer", Place.binding act "right"]
def second := base.below [Layout.slots, 1]

def bindings : Option Store := do
  let src := "fn pick(p: &[Array<u8, 2>], q: &[Array<u8, 2>]) -> result: u8 reads(p), reads(q) {\n" ++
    "  let a = &p^[1_u64..2_u64];\n  let b = &a^[0_u64][1_u64..2_u64];\n" ++
    "  let c = &b^[0_u64];\n  let d = &q^[1_u64][1_u64];\n" ++
    "  let e = &q^[1_u64][2_u64..2_u64];\n  return 0_u8;\n}\n"
  let .derived t _ := judgeRecord .source (bytesOf src) | none
  let code := codeOf (readSource t)
  let rows := [base.below [Layout.slots, 0], second]
  let initial := (atByte 169).setRoot (.binding act "p") (some (.range base.run rows left))
  let mut s := initial.setRoot (.binding act "q") (some (.range base.run rows right))
  for n in [:5] do
    let .ok next _ _ := execRow {} (Code.rowAt code { fn := "pick", pos := [n] } act) s [] | none
    s := next
  return s

def holds (name : String) (n : Nat) (h : Held) : Bool :=
  sameHeld (bindings.bind fun s => s.get? (Place.binding act (binderName name [n]))) (some h)

def lastByte := second.below [Layout.slots, 1]
#guard holds "a" 0 (.range (base.run.advance 1) [second] left)
#guard holds "b" 1 (.range (second.run.advance 1) [lastByte] left)
#guard holds "c" 2 (.ref lastByte left)
#guard holds "d" 3 (.ref lastByte right)
#guard holds "e" 4 (.range (second.run.advance 2) [] right)

end Aliases

-- MSR-3 selects different stores for the same nested read.
def matrixTy := RelProbe.T.arr (.arr (.int 8 false))
def byteFrame : RelFrame RelProbe.setting :=
  { entry := atByte 168, now := atByte 169, history := [RelProbe.rootOf "p"],
    roots := [RelProbe.entryOf "p" (.ref matrixTy) capture] }

def cell (i j : Int) : Term :=
  .index (.index (RelProbe.deref "p") (RelProbe.lit i)) (RelProbe.lit j)

#guard evalInt RelProbe.setting byteFrame (.entry (cell 0 1)) == some 168
#guard evalInt RelProbe.setting byteFrame (cell 0 1) == some 169
#guard evalInt RelProbe.setting byteFrame (cell 1 2) == none

-- A subrange of the reversed capture starts at its second row. The call
-- writes just the last byte of that row [STATE-3]. Give every other byte
-- a different post-call value to detect copying a whole row or root.
def projection (a b : Owned) : Owned := .agg false 0 (.full a (.full b .nil))

#guard
  let src : RangeSource := ⟨"p^", "q", some "p", []⟩
  let sub := Held.range base.run [base.below [Layout.slots, 0]]
  let row : RowRegion := { path := [.index "i", .index "j"] }
  let old := projection (bytes 195 169) (bytes 11 12)
  let post := projection (bytes 50 51) (bytes 52 53)
  let result := src.applyRegion StateProbe.stSetting row [("i", some 0), ("j", some 1)]
    (some base) (some capture) (some sub) (some (RelProbe.T.ref matrixTy)) (some old) (some old) (some (.owned post))
  sameHeld result (some (.owned (projection (bytes 195 169) (bytes 11 53))))

-- STATE-5 ranges over both indices. Only the outer selection uses the
-- projection, and only hi changes in each inner array of pairs.
def pairRow (a b : Int) : Owned :=
  OwnFixture.storage 2 2 0 [some (RelProbe.pairV a b a), some (RelProbe.pairV a (b + 1) a)]

#guard
  let fs := StateProbe.sig [("p", RelProbe.T.ref (.arr (.arr .pair)), true)]
  let entering := entryRoots StateProbe.stSetting { fs with ranges := [("p", .contiguous)] }
  let h : HeaderInfo := { name := "L", writes := [("p^", { path := [.index "i", .index "j", .field "hi"] })] }
  let st := headerValues StateProbe.stSetting StateProbe.derives entering h
  let old := projection (pairRow 10 11) (pairRow 20 21)
  let fresh := projection (pairRow 30 31) (pairRow 40 41)
  let v : SValuation := {
    place := fun x => if x == "p^" then some base else none
    took := fun _ => none
    base := fun x => if x == entryVerName "p^" then some old else none
    own := fun x => [("L p^", Held.owned fresh), ("&p", capture)].lookup x }
  let values := evalAll StateProbe.stSetting v st
  (contentValue values "L p^").any (·.same (projection (pairRow 10 31) (pairRow 20 41)))

end Nested

end ArrayLayoutProbe
