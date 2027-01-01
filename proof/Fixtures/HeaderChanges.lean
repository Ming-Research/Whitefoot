import Fixtures.StateCounterexamples
import Whitefoot.ObligationProblem.Translate
import Whitefoot.StateProof.Header.Windows

/-!
# A loop's header over a cell whose window grows (STATE-3, STATE-5, OP-10)

A loop grows the window in `cell`, which holds the elements 7 and 8 and a
capacity of 2 on entering the loop. Growth changes the capacity alone, so the
header version holds the entering length and elements, and a capacity of its
own, whatever value of its own the valuation gives it. With the whole cell
taken as changed, as its effect row would have it, the header version holds
nothing of the entering cell.

The last part runs the operation table's rows and compares each new window
with its overlay, on a growth to another number of slots and on a ring.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderChanges

def measureWord : String → Option Nat
  | "len" => some Layout.len
  | "cap" => some Layout.cap
  | "head" => some Layout.head
  | _ => none

/-- A cell of a window: `Pair` stands for the cell's type, whose one part
`inner` is the window, an array type here. `grows` is the record of the
growth row, and `rewrites` a function of the source with the same effect
row. -/
def cells : StateSetting :=
  { cx with
    toRelSetting := { setting with
      field := fun t f => if setting.sameTy t T.pair && f == "inner" then some (0, T.arr u64) else tField t f
      measure := fun t m w =>
        if setting.sameTy t (T.arr u64) then
          (measureWord m).bind fun i => (natAt? w [i]).map Int.ofNat
        else tMeasure t m w }
    measurePath := fun t _ m =>
      if setting.sameTy t (T.arr u64) then (measureWord m).map fun i => [i] else none
    typed := fun w t =>
      if setting.sameTy t T.pair then
        match w with
        | .agg true 0 (.full x .nil) => ((WindowLayout.machine false).view x).isSome
        | _ => false
      else cxTyped w t
    rowOp := fun f => if f == "grows" then some "grow" else none
    rowWrites := fun f => if f == "grows" || f == "rewrites" then [("cell", { path := [] })] else [] }

def window (es : List Owned) (cap : Nat) (head : Nat := 0) : Owned :=
  .agg false 0 (.full (u64V es.length) (.full (u64V cap) (.full (u64V head)
    (.full (.agg false 0 (Parts.ofList (View.slots { elems := es, cap, head }))) .nil))))

def cell (es : List Int) (cap : Nat) : Owned := rebox (window (es.map u) cap)

/-! ## The places the record of a row changes -/

def capacity : ChangedPlace := { path := [.field "inner"], word := some "cap" }
def whole : ChangedPlace := { path := [] }

#guard (cells.rowChanges "grows").filterMap (·.2.changed []) == [capacity]
#guard (cells.rowChanges "rewrites").filterMap (·.2.changed []) == [whole]
-- The record of the row writes the whole cell all the same [OP-10].
#guard cells.rowWrites "grows" == [("cell", { path := [] })]

/-! ## The places a call gives a header

The setting's own list says nothing of a header until a call's edge
substitutes the actual path (`SymEdge.changes`), which `headerOf` reads. -/

def rows : StateSetting :=
  { cells with
    rowOp := fun f => if f == "grows" then some "grow" else if f == "fronts" then some "place_front" else none
    rowWrites := fun _ => [("formal", { path := [] })] }

/-- An edge that calls `callee` with a reference to the place `path` of `r`. -/
def calling (callee : String) (path : SPath) : SymEdge rows :=
  { src := { fn := "f", pos := [0] }, k := 0, dst := { fn := "f", pos := [1] }, passed := [],
    acts := [.form "ref" "r" path T.pair none],
    call := some {
      info := {
        callee, values := [], refs := [("formal", "ref")], result := "out", resultTy := T.pair, site := "s",
        contract := { params := ["formal"], result := "result", requires := [], ensures := [] } },
      after := [] } }

#guard ((calling "grows" [.field "left"]).changes default).map (·.2) ==
  [some ("r", { path := [.field "left", .field "inner"], word := some "cap" })]
#guard ((calling "fronts" [.field "inner"]).changes default).map (·.2) ==
  [some ("r", { path := [.field "inner"], word := some "len" }),
   some ("r", { path := [.field "inner"], word := some "head" }),
   some ("r", { path := [.field "inner", .index "*"] })]
-- A function that is no table row changes all it writes, whatever its body calls.
#guard ((calling "rewrites" [.field "inner"]).changes default).map (·.2) == [some ("r", { path := [.field "inner"] })]

/-! ## The header version -/

def entering : State cells :=
  stateAtEntry cells
    { fn := "f", params := [("cell", T.pair, false)],
      contract := { params := ["cell"], result := "result", requires := [], ensures := [] }, ctx := {} }

def loop (c : ChangedPlace) : HeaderInfo := { name := "L", writes := [("cell", c)] }
def atHeader (c : ChangedPlace) : State cells := header cells (fun _ _ => false) entering (loop c)

def before : Owned := cell [7, 8] 2

/-- An arrival at the header whose cell holds `w`. -/
def arrival (w : Owned) : ArrivalAt cells :=
  { store := storeOf [("cell", .owned w)], entry := storeOf [("cell", .owned before)], history := [],
    place := fun r => some (pl r), took := fun _ => none }

def valued (w own : Owned) : SValuation :=
  { base := fun x => if x == "entry cell" then some before else none,
    own := fun x => if x == "L cell" then some (.owned own) else none,
    took := fun _ => none, place := (arrival w).place }

def covered (c : ChangedPlace) (w own : Owned) : Bool :=
  (checkCovers cells (atHeader c) (arrival w) (valued w own) (fun _ => "")).problems.isEmpty

/-- What the header version holds where the valuation gives it `own`. -/
def content (c : ChangedPlace) (own : Owned) : Option Owned :=
  contentValue (evalAll cells (valued before own) (atHeader c)) "L cell"

/-- The word of the length and the elements 7 and 8 of the entering cell. -/
def keeps (w : Owned) : Bool :=
  w.at? [0, Layout.len] == some (u64V 2) && w.at? [0, Layout.slots, 0] == some (u 7) &&
    w.at? [0, Layout.slots, 1] == some (u 8)

def owns : List Owned := [cell [9, 9] 2, cell [9, 9] 3, cell [9, 9, 9] 4, cell [5, 6, 7, 8] 8]

#guard entering.WellFormed && (loop capacity).formedIn entering [entering] && (loop whole).formedIn entering [entering]
-- Each arrival after growths is covered, whatever the new capacity.
#guard [2, 3, 4, 8].all fun n => covered capacity (cell [7, 8] n) (cell [7, 8] n)
-- The header version has the entering length and elements for every own value.
#guard owns.all fun own => (content capacity own).any keeps
-- Its capacity is its own value's, so the entering one is not given.
#guard owns.all fun own => (content capacity own).bind (·.at? [0, Layout.cap]) == own.at? [0, Layout.cap]
#guard (content capacity (cell [9, 9, 9] 4)).bind (·.at? [0, Layout.cap]) != before.at? [0, Layout.cap]
-- With the whole cell taken as changed, neither the length nor an element is given.
#guard owns.all fun own => !(content whole own).any keeps

/-! Two arrivals compared by the same overlay: an iteration that changes an
element or the length does not pass for one that grows, and the header does
not cover it. -/

def over (o o' : Owned) : Owned := headerOverlay cells false o o' T.pair [capacity]

#guard [2, 3, 4, 8].all fun n => over before (cell [7, 8] n) == cell [7, 8] n
#guard over (cell [7, 8] 4) (cell [7, 8] 8) == cell [7, 8] 8
#guard [cell [7, 9] 2, cell [7, 9] 4, cell [7] 4, cell [7, 8, 9] 4].all fun w =>
  over before w != w && !covered capacity w w && covered whole w w

/-! ## The rows themselves -/

open StateProof.WindowChanges

def slotsTy : Ty := Ty.prelude "Slots" [Ty.u64]
def pagedTy : Ty := Ty.prelude "Paged" [Ty.u64]
def ringTy : Ty := Ty.prelude "Ring" [Ty.u64]
def boxed (t : Ty) : Ty := Ty.prelude "Box" [t]

#guard (winGrow.admits [boxed slotsTy, Ty.u64]).isSome && (winGrowPaged.admits [boxed pagedTy, Ty.u64]).isSome
#guard ((winGrow.eval Layouts.machine [boxed slotsTy, Ty.u64] [before, u64V 5]).map (·.windows)) == some [cell [7, 8] 5]
#guard ((winGrowPaged.eval Layouts.machine [boxed pagedTy, Ty.u64] [before, u64V 5]).map (·.windows)) ==
  some [cell [7, 8] 5]
#guard argumentChanges "grow" == [capacity] && argumentChanges "grow_paged" == [capacity]

/-- Whether the window a front row leaves is the ring before it with the
listed places taken from the new one. -/
def frontAgrees (row : WindowRow) (tys : List Ty) (vs : List Owned) (changes : List ChangedPlace) : Bool :=
  match vs, (row.eval Layouts.machine tys vs).map (·.windows) with
  | w :: _, some [w'] => w != w' && headerOverlay cells false w w' (T.arr u64) changes == w'
  | _, _ => false

def ring : Owned := window [u 7, u 8] 4 3

#guard (winPlaceFront.admits [ringTy, Ty.u64]).isSome && (winTakeFront.admits [ringTy]).isSome
#guard frontAgrees winPlaceFront [ringTy, Ty.u64] [ring, u 6] (argumentChanges "place_front")
#guard frontAgrees winTakeFront [ringTy] [ring] (argumentChanges "take_front")
-- Each listed place is one the rows change.
#guard ["place_front", "take_front"].all fun op => (argumentChanges op).all fun c =>
  let rest := (argumentChanges op).filter (· != c)
  !(if op == "place_front" then frontAgrees winPlaceFront [ringTy, Ty.u64] [ring, u 6] rest
    else frontAgrees winTakeFront [ringTy] [ring] rest)

/-- The setting's windows lie as the theorems of `StateProof/Header/Windows.lean`
ask. -/
theorem cells_window : MachineWindow cells (T.arr u64) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

example : ∀ w, cells.measurePath (T.arr u64) w "head" = some [Layout.head] := fun _ => rfl

example : cells.field T.pair "inner" = some (0, T.arr u64) := rfl

/-! ## A length one reference writes beside an element another reads

A loop adds elements to a ring through `b`, while the state reads `a[i]` of the
same ring. No change is listed of `a`'s referent, whose observation compares
of the length only whether it admits `i`. A ring's start and capacity are
compared whole. -/
namespace GrownBeside

def rings : StateSetting :=
  { IndexSupport.layout with
    listedLayout := fun _ => none
    toRelSetting := { IndexSupport.layout.toRelSetting with
      slotsPath := fun _ => [Layout.slots]
      slot := fun _ w z => do
        let n ← natAt? w [Layout.len]
        let c ← natAt? w [Layout.cap]
        let h ← natAt? w [Layout.head]
        guard (0 ≤ z ∧ z < Int.ofNat n)
        return (h + z.toNat) % c }
    layoutSupport := fun _ _ _ => [[Layout.cap], [Layout.head]]
    rowPaths := fun _ x => if x == "a" then [{ path := [.index "i"] }] else []
    rowWrites := fun _ => [("b", { path := [], selection := .measure "len" })] }

def rows : EntrySig rings :=
  { fn := "fill_up",
    params := [("a", T.ref (T.arr u64), true), ("b", T.ref (T.arr u64), true), ("i", u64, false)],
    ctx := { params := [("a", T.ref (T.arr u64)), ("b", T.ref (T.arr u64)), ("i", u64)] },
    contract := { params := ["a", "b", "i"], result := "out", requires := [], ensures := [] } }

def entering : State rings := entryRoots rings rows

def growing : HeaderInfo :=
  { name := "L", writes := [("b^", { path := [], word := some "len" }), ("b^", { path := [.index "*"] })] }

/-- An arrival at the header whose ring holds `w`, the position being 0. -/
def arrival (w : Owned) : ArrivalAt rings :=
  { store := storeOf [("w", .owned w), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o 0)],
    entry := storeOf [("w", .owned (window [u 7] 4)), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o 0)],
    history := [], took := fun _ => none, place := fun r => some (pl (if r == "a^" || r == "b^" then "w" else r)) }

/-- What the header's list says of the referent of each reference: the earlier
content with the changed places taken from the later one is observed as the
later one. -/
def listedKept (w w' : Owned) : Bool :=
  entering.roots.all fun (r, ver) => (entering.formal? r).all fun d =>
    match (arrival w).capture d, entering.tyOf ver with
    | some ref, some ty =>
      let seen := observedEach entering d ((arrival w).inputs d) (arrival w).entry ty
      let over := fun o o' => headerOverlay rings false o o' ty ((growing.writes.filter (·.1 == r)).map (·.2))
      match captureContents (arrival w).store ref, captureContents (arrival w').store ref with
      | some o, some o' => seen (some (over o o')) == seen (some o')
      | _, _ => false
    | _, _ => false

#guard entering.WellFormed && ["a^", "b^"].all fun r => (entering.formal? r).isSome
#guard listedKept (window [u 7] 4) (window [u 7, u 8] 4) && listedKept (window [u 7] 4) (window [u 7, u 8, u 9] 4)
-- The element changed.
#guard !listedKept (window [u 7] 4) (window [u 9, u 8] 4)
-- The element lies in another slot, the ring's start having changed.
#guard !listedKept (window [u 7] 4) (window [u 7, u 8] 4 1)
-- The slot is the same, and the capacity is not.
#guard !listedKept (window [u 7] 4) (window [u 7, u 8] 8)
-- The ring no longer holds the element.
#guard !listedKept (window [u 7] 4) (window [] 4)

end GrownBeside

section Payloads

open Kernel.ObligationProblem

-- STATE-3 and STATE-5 keep the tag when only the payload changes.
-- These checks concern the value of the tag, not permission to reselect.
private def changedAt (write : ChangedPlace) (read : Der.Shape) : Bool :=
  (changedShapes cells [.tag, .field "cell", .payload "Some" "value", .field "other"] T.pair write).any
    (·.covers read)

private def innerWrite : ChangedPlace := { path := [.field "cell", .payload "Some" "value"] }

#guard !changedAt innerWrite [some 1, some 0]
#guard changedAt innerWrite [some 1, some 2]
#guard !changedAt innerWrite [some 3, some 0]
#guard !changedAt { path := [.field "other"] } [some 1, some 0]
#guard !changedAt { above := some innerWrite.path, path := [.field "other"] } [some 1, some 0]
#guard !changedAt { above := some [.field "cell"], path := [.payload "Some" "value"] } [some 1, some 0]

end Payloads

end HeaderChanges

end StateCounter
