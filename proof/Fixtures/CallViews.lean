import Whitefoot.StateProof.OwnWrite
import Fixtures.StateCounterexamples
import Fixtures.CallsTesting
import Fixtures.DeclaredPlaces

/-!
# One call as chapter 9 and as the states judge it

EFF-5 is judged of a call on chapter 9's view of the callee
(`eff5Check`). The arrival at the callee's entry asks the same of the store,
on the symbolic code's view (`comparedApart`). Each section has a call that
both judge, and what makes the two answers agree or differ.
-/

namespace CallViews

open Kernel

/-! ## A view that leaves out a write

`shift` reads through `a` and writes through `b`, and a call passes one place
for both. Chapter 9 refuses the call on the row the source writes. A view of
the function without its write accepts it, and the places the callee reads and
writes are one. -/
namespace DroppedWrite

open Probe.Calls

def text : String := DeclaredPlaces.program
  "fn shift(a: &u64, b: &u64) -> made: u64 reads(a), writes(b) {\n  set b^ = a^;\n  return 1_u64;\n}\n\n" []

/-- Whether the places `shift`'s row names are apart at an entry that passes
the bindings `x` and `y`; none where the source does not read. -/
def apart (x y : String) : Option Bool :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let σ := Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree)
    let sp := DeclaredPlaces.declaredParams tree none
    ((readSource tree).fn? "shift").bind fun f => (sp.entry f).map fun sig =>
      comparedApart σ sig (StateProbe.storeOf [("one", StateProbe.o 1), ("two", StateProbe.o 2)])
        ((sig.params.zip [x, y]).map fun (p, at_) =>
          { name := p.1, root := RelProbe.rootOf p.1, held := .ref (StateProbe.pl at_), ty := p.2.1 })

/-- `shift`'s boundary in chapter 9's view, with this row. -/
def shift (row : EffRow) : Boundary FTy Clause := bnd [refP "a" .u64, refP "b" .u64] row

def written : EffRow := [ent .reads "a" [], ent .writes "b" []]

def call (x y : String) : CallSite := { callee := "shift", args := [.ref [loc x], .ref [loc y]] }

#guard apart "one" "two" == some true
#guard (eff5Check (overlapAt []) (shift written) (call "one" "two")).isNone
#guard apart "one" "one" == some false
#guard (eff5Check (overlapAt []) (shift written) (call "one" "one")).isSome
-- Without the write the check accepts, and the states' view refuses still.
#guard (eff5Check (overlapAt []) (shift [ent .reads "a" []]) (call "one" "one")).isNone

end DroppedWrite

/-! ## A length beside an element

`grow` reads an element through `a` and adds one through `b`: its row is
`reads(a[i]), writes(b.next), writes(b.len)`. A call passes one window for
both, and the state proves `i < w.len`. A measure overlaps no slot [WIN-2], and
the new element's slot is no other's, so both accept. In the store the
lookup of element `i` reads the word the length is in, which takes no part in
the comparison (`ComparedPart.compatible`).

The two agree to refuse once the row also reads `a.len`, as the row of a
function does that proves the bound from the length. -/
namespace LengthBesideElement

open Probe.Calls RelProbe StateProbe StateCounter

def next : RowRegion := { path := [], selection := .window "next" }
def len : RowRegion := { path := [], selection := .measure "len" }
def element : RowRegion := { path := [.index "i"] }

/-- Windows whose word 0 is the length, the slots after it. `grow` reads the
length besides its element where `reads` says so; `place_back` has the
prelude's row. -/
def windows (reads : Bool) : StateSetting :=
  { IndexSupport.layout with
    rowPaths := fun fn x => if fn == "grow" && x == "a" then element :: (if reads then [len] else []) else []
    rowWrites := fun fn => if fn == "grow" then [("b", next), ("b", len)]
      else if fn == "place_back" then [("window", next), ("window", len)] else []
    rowSlots := fun ty w sel idx => if sel == .window "next" then
        (IndexSupport.lengthWord w).map fun n => [n.toNat + 1]
      else WriteGaps.everySlot IndexSupport.layout.toRelSetting ty w sel idx }

def window : T := T.arr u64

def sig (reads : Bool) : EntrySig (windows reads) :=
  { fn := "grow", params := [("a", T.ref window, true), ("b", T.ref window, true), ("i", u64, false)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window), ("i", u64)] },
    contract := { params := ["a", "b", "i"], result := "out", requires := [], ensures := [] } }

/-- `grow` entered with element 0 of a window of one element, and room for
another. -/
def entered (reads : Bool) : ArrivalAt (windows reads) :=
  let s := storeOf [("w", .owned (projV [1, 3, 7])), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o 0)]
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "a^" || r == "b^" then "w" else r)) }

/-- Whether the places `grow`'s row names are apart at the entry. -/
def apart (reads : Bool) : Bool :=
  comparedApart (windows reads) (sig reads) (entered reads).entry (entryFrame _ (sig reads) (entered reads)).roots

/-- `grow`'s boundary in chapter 9's view, and the call. -/
def grow (reads : Bool) : Boundary FTy Clause :=
  bnd [refP "a", refP "b", valP "i"] ([ent .reads "a" [.index "i"]] ++
    (if reads then [ent .reads "a" [.measure "len"]] else []) ++
    [ent .writes "b" [.part .next], ent .writes "b" [.measure "len"]])

def call : CallSite :=
  { callee := "grow", args := [.ref [loc "w"], .ref [loc "w"], .byValue false none [] "i"] }

/-- OWN-7's judgment at the call, with the length a word before the slots,
where the state proves `i < w.len` or does not. -/
def judged (below : Bool) : OverlapAt FTy :=
  { overlapAt [] with
    pr := fun q => match q with
      | .ltLen k base => below && k == symIx "i" && base == ⟨.binding "w", []⟩
      | _ => false
    resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
      | .measure "len" => .measure Layout.len
      | s => stepOf s⟩) }

#guard (eff5Check (judged true) (grow false) call).isNone
#guard (eff5Check (judged false) (grow false) call).isSome
#guard (eff5Check (judged true) (grow true) call).isSome
#guard !apart true
#guard apart false

/-! In `grow`, `place_back(window: &b, ..)` writes both places in one row. The
write of the length is not apart from what `a` protects. -/

def body (reads : Bool) : State (windows reads) := entryRoots (windows reads) (sig reads)

def placeBack (reads : Bool) : CallInfo (windows reads) :=
  { callee := "place_back", values := [], refs := [("window", "&b")], ctx := { params := [("window", T.ref window)] },
    contract := { params := ["window"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }

def values (reads : Bool) : SValuation :=
  { base := fun x => some (if x == entryVerName "i" then u 0 else projV [1, 3, 7]), own := fun _ => none,
    place := (entered reads).place, took := fun _ => none }

/-- Each place `place_back` writes, with whether it is apart from what the
other parameters of `grow` read. -/
def written (reads : Bool) : List (Place × Bool) :=
  (callPlaces (windows reads) (body reads) (placeBack reads) (values reads) (entered reads).store).map fun (r, p) =>
    (p, placeApart (body reads) (entered reads) r p)

#guard (body false).WellFormed && WriteGaps.coveredBy (body false) (entered false) (values false)
#guard written false == [((pl "w").below [2], true), ((pl "w").below [0], false)]

end LengthBesideElement

/-! ## A step's own write beside a lookup

`put` has the row `reads(a[i]), writes(b[j])` and is entered with one window of
two elements for both, `i` being 0 and `j` 1. The lookup through `a` reads the
length, which the row does not declare. The step `set b^[j] = ..` is apart from
that word because the comparison of the arguments still speaks of what `a`
shows (`stillCompared`), before the write and after it: what `ownWrite_words`
takes. -/
namespace OwnWriteBesideLookup

open StateProbe RelProbe StateCounter StateProof.OwnWrite

def slot (x : String) : RowRegion := { path := [.index x] }

def windows : StateSetting :=
  { IndexSupport.layout with
    rowPaths := fun _ x => if x == "a" then [slot "i"] else []
    rowWrites := fun _ => [("b", slot "j")]
    rowSlots := WriteGaps.everySlot IndexSupport.layout.toRelSetting }

def window : T := T.arr u64

def sig : EntrySig windows :=
  { fn := "put", params := [("a", T.ref window, true), ("b", T.ref window, true), ("i", u64, false), ("j", u64, false)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window), ("i", u64), ("j", u64)] },
    contract := { params := ["a", "b", "i", "j"], result := "out", requires := [], ensures := [] } }

/-- `put` entered with these positions. -/
def entered (i j : Int) : ArrivalAt windows :=
  let s := storeOf [("w", .owned (projV [2, 3, 7])), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o i), ("j", o j)]
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "a^" || r == "b^" then "w" else r)) }

/-- The arrival after the write of `b[1]`. -/
def after : ArrivalAt windows :=
  { entered 0 1 with store := (entered 0 1).store.setRoot (rootOf "w") (some (.owned (projV [2, 3, 9]))) }

def body : State windows := entryRoots windows sig

/-- Whether the arguments are apart at entry, and whether the comparison still
says at the arrival `a` what `ownWrite_words` takes of a write at `q`. -/
def compared (i j : Int) (a : ArrivalAt windows) (q : Place) : Option (Bool × Bool) := do
  let parts ← comparisonParts windows sig (entered i j).entry (entryFrame windows sig (entered i j)).roots
  let d ← body.formal? "a^"
  let ty ← (body.rootVer "a^").bind body.tyOf
  let h ← a.capture d
  return (ComparedPart.separated parts, stillCompared body a parts "b" q d ty h)

def written : Place := (pl "w").below [2]

#guard compared 0 1 (entered 0 1) written == some (true, true)
#guard compared 0 1 after written == some (true, true)
#guard attributedWrite body (entered 0 1) "b^" written true && placeApart body (entered 0 1) "b^" written
-- One position for both: the comparison refuses the call.
#guard (compared 1 1 (entered 1 1) written).map (·.1) == some false
-- The word of the length lies in no place the row writes.
#guard (compared 0 1 (entered 0 1) ((pl "w").below [0])).map (·.2) == some false

end OwnWriteBesideLookup

end CallViews
