import Fixtures.HeaderChanges
import Fixtures.DeclaredPlaces

/-!
# What a call of an operation table row gives (STATE-3, OP-17, OP-11)

A call of a row through its record gives each window it is passed, and its
result, what the row's Result value and Result facts cells give, and an
exchange gives each place the other's old value. Every wanted window below is
written by hand from the cells and compared for several values of its own, so
that a state that leaves a written place unknown fails. A function of the
source with the same effect row still leaves what it writes unknown.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace CallValues

open HeaderChanges (window cell cells slotsTy pagedTy boxed)

/-- The rows' records by their names, each with its row and its parameters in
order, a reference marked. -/
def records : List (String × WindowRow × List (String × Bool)) :=
  [("place_back", winPlaceBack, [("w", true), ("v", false)]),
   ("take_back", winTakeBack, [("w", true)]),
   ("insert_at", winInsertAt, [("w", true), ("i", false), ("v", false)]),
   ("remove_at", winRemoveAt, [("w", true), ("i", false)]),
   ("append", winAppend, [("dst", true), ("src", true)]),
   ("split_off", winSplitOff, [("src", true), ("i", false), ("dst", true)]),
   ("grow", winGrow, [("w", true), ("c", false)]),
   ("grow_paged", winGrowPaged, [("w", true), ("c", false)])]

/-- `rewrites` is a function of the source with the row of `grow`. -/
def paramsOf (f : String) : List (String × Bool) :=
  if f == "rewrites" then [("w", true), ("c", false)] else ((records.lookup f).map (·.2)).getD []

/-- The type of table row `op`'s operand: `Pair` stands for the box of a
window, as in `HeaderChanges`. -/
def tableTy (op : String) : T → Option Ty
  | .pair => some (boxed (if op == "grow_paged" then pagedTy else slotsTy))
  | .arr _ => some slotsTy
  | .int 64 false => some Ty.u64
  | _ => none

/-- What a record's row gives at its operands, by the row's own function
[OP-17]. -/
def rowGives (op : String) (operands : List (T × Owned)) : Option (List Owned × Owned) := do
  let (row, _) ← records.lookup op
  let r ← row.eval Layouts.machine (← operands.mapM fun o => tableTy op o.1) (operands.map (·.2))
  some (r.windows, r.result)

/-- The setting: each record writes every window it is passed whole and
gives what its row does. -/
def tables : StateSetting :=
  { cells with
    rowOp := fun f => (records.lookup f).map fun _ => f
    rowWrites := fun f => (paramsOf f).filterMap fun (x, isRef) => if isRef then some (x, { path := [] }) else none
    rowStored := rowGives }

/-! ## The state after a call -/

/-- A call's caller: the windows `x0`, `x1`, … with a reference to each, and
the values it passes. -/
def caller (ty : T) (ws : List Owned) (vals : List Int) : State tables :=
  ({} : State tables).applyAll <|
    ws.zipIdx.flatMap (fun (w, k) =>
      [.lit s!"a{k}" w ty, .declare s!"x{k}" s!"x{k}" s!"a{k}" s!"x{k} start", .form s!"r{k}" s!"x{k}" [] (T.ref ty) none]) ++
    vals.zipIdx.map fun (z, k) => .lit s!"v{k}" (u z) u64

/-- The call of `callee` at `site`, its references and then its values taken in
order. -/
def calling (callee : String) (ty : T) (site : String := "call") (vals : List String := ["v0", "v1"]) : CallInfo tables :=
  let ps := paramsOf callee
  { callee, site, result := site ++ "ed", resultTy := u64
    refs := ((ps.filter (·.2)).map (·.1)).zipIdx.map fun (x, k) => (x, s!"r{k}")
    values := ((ps.filter (!·.2)).map (·.1)).zip vals
    ctx := { params := ps.map fun (x, isRef) => (x, if isRef then T.ref ty else u64) }
    contract := { params := ps.map (·.1), result := "result", requires := [], ensures := [] } }

/-- A valuation that gives every version and result of its own `own`. -/
def owning (own : Owned) : SValuation :=
  { base := fun _ => none, own := fun _ => some (.owned own), took := fun _ => none, place := fun r => some (pl r) }

/-- What the state `st` gives the windows and the value `out`. -/
def gives (st : State tables) (n : Nat) (out own : Owned) (result : String) : List (Option Owned) × Bool :=
  let memo := evalAll tables (owning own) st
  ((List.range n).map fun k => (st.rootVer s!"x{k}").bind (contentValue memo), contentValue memo (st.canon result) == some out)

def after (callee : String) (ty : T) (ws : List Owned) (vals : List Int) : State tables :=
  callContinuation tables (caller ty ws vals) (calling callee ty)

/-- Values the valuation may give what is unknown. -/
def owns (ty : T) : List Owned :=
  if ty == T.pair then [cell [9, 9] 2, cell [] 7] else [window [u 9, u 9] 2, window [] 7]

/-- Whether a call gives the windows `want` and the result `out` for every
value of its own. -/
def given (callee : String) (ty : T) (ws : List Owned) (vals : List Int) (want : List Owned) (out : Owned) : Bool :=
  let st := caller ty ws vals
  st.WellFormed && (calling callee ty).formedIn st &&
    (owns ty).all fun own => gives (after callee ty ws vals) ws.length out own "called" == (want.map some, true)

def slots (es : List Int) (cap : Nat) : Owned := window (es.map u) cap
def list : T := T.arr u64

mutual
partial def showO : Owned → String
  | .int _ _ z => toString z
  | .unit => "unit"
  | .agg h t ps => s!"{if h then "box" else "agg"}{t}[{showP ps}]"
  | _ => "?"
partial def showP : Parts → String
  | .nil => ""
  | .vacant r => "_ " ++ showP r
  | .full v r => showO v ++ " " ++ showP r
end
def showH : Option Held → String
  | some (.owned w) => showO w
  | some (.ref p _) => s!"ref {p.path}"
  | some _ => "range"
  | none => "none"
def probe (callee : String) (ty : T) (ws : List Owned) (vals : List Int) : String :=
  let st := caller ty ws vals
  let after := after callee ty ws vals
  let own := ((owns ty).head?).getD .unit
  let memo := evalAll tables (owning own) after
  s!"{callee}: wf {st.WellFormed} formed {(calling callee ty).formedIn st} roots {after.roots} " ++
    "; ".intercalate (after.nodes.map fun n => s!"{n.name} = {showH (contentIn memo n.name)}") ++
    s!" typed {ws.map (fun w => tables.typed w ty)}"
#eval probe "grow" T.pair [cell [7, 8] 2] [5]
#eval probe "rewrites" T.pair [cell [7, 8] 2] [5]
#eval probe "insert_at" list [slots [7, 8, 9] 5] [1, 4]
#eval probe "append" list [slots [7] 5, slots [8, 9] 3] []
#eval probe "place_back" list [slots [7] 3] [8]
#eval (records.map fun (f, _, ps) => (f, (tableTy f (T.arr u64)).isSome, ((rowGives f ((ps.map fun (_, r) => if r then (if f == "grow" || f == "grow_paged" then (T.pair, cell [7, 8] 3) else (T.arr u64, slots [7, 8] 9)) else (u64, u 1)))).map fun (w, r) => (w.map showO, showO r))))

-- Growth keeps the length and the elements and gives the new capacity [OP-10].
#guard given "grow" T.pair [cell [7, 8] 2] [5] [cell [7, 8] 5] .unit
#guard given "grow_paged" T.pair [cell [7, 8] 2] [5] [cell [7, 8] 5] .unit
-- The elements below the index stay, and those from it move by one.
#guard given "insert_at" list [slots [7, 8, 9] 5] [1, 4] [slots [7, 4, 8, 9] 5] .unit
#guard given "remove_at" list [slots [7, 8, 9] 5] [1] [slots [7, 9] 5] (u 8)
#guard given "split_off" list [slots [7, 8, 9] 5, slots [4] 6] [1] [slots [7] 5, slots [4, 8, 9] 6] .unit
-- The destination takes the source's elements past its own, and the source is empty.
#guard given "append" list [slots [7] 5, slots [8, 9] 3] [] [slots [7, 8, 9] 5, slots [] 3] .unit
-- The slot at the old length holds the argument, and taking it back gives it.
#guard given "place_back" list [slots [7] 3] [8] [slots [7, 8] 3] .unit
#guard given "take_back" list [slots [7, 8] 3] [] [slots [7] 3] (u 8)
#guard
  let st := callContinuation tables (after "place_back" list [slots [7] 3] [8]) (calling "take_back" list "again" [])
  (owns list).all fun own => gives st 1 (u 8) own "agained" == ([some (slots [7] 3)], true)

/-- A window after a call, for the first value of its own. -/
def windowAfter (callee : String) (ty : T) (ws : List Owned) (vals : List Int) (k : Nat := 0) : Option Owned :=
  (owns ty).head?.bind fun own => ((gives (after callee ty ws vals) ws.length .unit own "called").1[k]?).join

-- What a row changes is not said to stay: the capacity after growth, and the
-- element at the index after an insertion.
#guard (windowAfter "grow" T.pair [cell [7, 8] 2] [5]).any fun w => w.at? [0, Layout.cap] != some (u64V 2)
#guard (windowAfter "insert_at" list [slots [7, 8, 9] 5] [1, 4]).any fun w => w.at? [Layout.slots, 1] != some (u 8)
-- A function of the source with the same effect row leaves its window a value of its own.
#guard (owns T.pair).all fun own =>
  gives (after "rewrites" T.pair [cell [7, 8] 2] [5]) 1 own own "called" == ([some own], true)

end CallValues

end StateCounter

/-! ## The exchange of two places [OP-11] -/

namespace DeclaredPlaces.CallValues

open Kernel Fixture

private def swapped (first second : String) := s!"  swap(first: {first}, second: {second});"
private def reads (x y : String) := [s!"  let y = {x};", s!"  let z = {y};", "  let w = z;"]

/-- Whether the state derives that the two places read at the statements `i`
and `i + 1` after an exchange hold 2 and 1, each the other's old value, and
derives neither to hold what it held before. -/
private def crossed (text : String) (i : Nat) : Bool :=
  derivedValues text [i + 1] "y" [1, 2] == [2] && derivedValues text [i + 2] "z" [1, 2] == [1]

private def scalars := ["  let a = 1_u64;", "  let b = 2_u64;"]

#guard crossed (program "" (scalars ++ [swapped "&a" "&b"] ++ reads "a" "b")) 3
#guard crossed (program "" (scalars ++ ["  let r = &a;", "  let t = &b;", swapped "r" "t"] ++ reads "a" "b")) 5

end DeclaredPlaces.CallValues
