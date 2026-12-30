import Fixtures.HeaderChanges
import Fixtures.DeclaredPlaces
import Whitefoot.Prelude.Storage
import Whitefoot.TypeProof.Storage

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

open HeaderChanges (window cell cells slotsTy pagedTy ringTy boxed)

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
   ("grow_paged", winGrowPaged, [("w", true), ("c", false)]),
   ("place_front", winPlaceFront, [("w", true), ("v", false)]),
   ("take_front", winTakeFront, [("w", true)]),
   ("clear", winClear, [("w", true)])]

/-- `rewrites` is a function of the source with the row of `grow`. -/
def paramsOf (f : String) : List (String × Bool) :=
  if f == "rewrites" then [("w", true), ("c", false)] else ((records.lookup f).map (·.2)).getD []

/-- The type of table row `op`'s operand: `Pair` stands for the box of a
window, as in `HeaderChanges`. -/
def tableTy (op : String) : T → Option Ty
  | .pair => some (boxed (if op == "grow_paged" then pagedTy else slotsTy))
  | .arr _ => some (if op == "place_front" || op == "take_front" then ringTy else slotsTy)
  | .int 64 false => some Ty.u64
  | _ => none

/-- What a record's row gives at its operands, by the row's own function
[OP-17]. -/
def rowGives (op : String) (operands : List (T × Owned)) : Option (List Owned × Owned) := do
  let (row, _) ← records.lookup op
  let r ← row.eval Layouts.machine (← operands.mapM fun o => tableTy op o.1) (operands.map (·.2))
  some (r.windows, r.result)

/-- The type of a call's result where it is unit: a type with no range, which
no other value here has. -/
def unitTy : T := .wordStorage

/-- The setting: each record writes every window it is passed whole and
gives what its row does. A window may have slots with no element. -/
def tables : StateSetting :=
  { cells with
    typed := fun w t => match w, t with
      | .unit, .wordStorage => true
      | w, .arr _ => ((WindowLayout.machine false).view w).isSome || ((WindowLayout.machine true).view w).isSome
      | w, t => cells.typed w t
    rowOp := fun f => (records.lookup f).map fun _ => f
    rowWrites := fun f => (paramsOf f).filterMap fun (x, isRef) => if isRef then some (x, { path := [] }) else none
    rowStored := rowGives
    rowRefs := fun f => (paramsOf f).zipIdx.filterMap fun ((x, isRef), i) => if isRef then some (x, i) else none }

/-! ## The state after a call -/

/-- A call's caller: the windows `x0`, `x1`, … with a reference to each, and
the values it passes. -/
def caller (ty : T) (ws : List Owned) (vals : List Int) : State tables :=
  ({} : State tables).applyAll <|
    ws.zipIdx.flatMap (fun (w, k) =>
      [.lit s!"a{k}" w ty, .declare s!"x{k}" s!"x{k}" s!"a{k}" s!"x{k} start", .form s!"r{k}" s!"x{k}" [] (T.ref ty) none]) ++
    vals.zipIdx.map fun (z, k) => .lit s!"v{k}" (u z) u64

/-- The type of what a call returns. -/
def resultOf (callee : String) : T := if ["take_back", "remove_at", "take_front"].contains callee then u64 else unitTy

/-- The call of `callee` at `site`, its references and then its values taken in
order. -/
def calling (callee : String) (ty : T) (site : String := "call") (vals : List String := ["v0", "v1"]) : CallInfo tables :=
  let ps := paramsOf callee
  { callee, site, result := site ++ "ed", resultTy := resultOf callee
    refs := ((ps.filter (·.2)).map (·.1)).zipIdx.map fun (x, k) => (x, s!"r{k}")
    values := ((ps.filter (!·.2)).map (·.1)).zip vals
    ctx := { params := ps.map fun (x, isRef) => (x, if isRef then T.ref ty else u64) }
    contract := { params := ps.map (·.1), result := "result", requires := [], ensures := [] } }

/-- A result a call of `callee` may return of its own. -/
def ownResult (callee : String) : Owned := if resultOf callee == u64 then u 99 else .unit

/-- A valuation that gives every version of its own `own`, and each result
of its own `out`. -/
def owning (own out : Owned) : SValuation :=
  { base := fun _ => none, own := fun x => some (.owned (if x.endsWith "ed" then out else own)), took := fun _ => none, place := fun r => some (pl r) }

/-- What the state `st` gives the windows, and whether it gives the result the
value `out`, where what is unknown of a window is `own` and a result's `other`. -/
def gives (st : State tables) (n : Nat) (out own other : Owned) (result : String) : List (Option Owned) × Bool :=
  let memo := evalAll tables (owning own other) st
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
    (owns ty).all fun own => gives (after callee ty ws vals) ws.length out own (ownResult callee) "called" == (want.map some, true)

def slots (es : List Int) (cap : Nat) : Owned := window (es.map u) cap
def list : T := T.arr u64

-- Growth keeps the length and the elements and gives the new capacity [OP-10].
#guard given "grow" T.pair [cell [7, 8] 2] [5] [cell [7, 8] 5] .unit
#guard given "grow_paged" T.pair [cell [7, 8] 2] [5] [cell [7, 8] 5] .unit
-- The elements below the index stay, and those from it move by one.
#guard given "insert_at" list [slots [7, 8, 9] 5] [1, 4] [slots [7, 4, 8, 9] 5] .unit
#guard given "remove_at" list [slots [7, 8, 9] 5] [1] [slots [7, 9] 5] (u 8)
#guard given "split_off" list [slots [7, 8, 9] 5, slots [4] 6] [1] [slots [7] 5, slots [4, 8, 9] 6] .unit
-- The destination takes the source's elements past its own, and the source is empty.
#guard given "append" list [slots [7] 5, slots [8, 9] 3] [] [slots [7, 8, 9] 5, slots [] 3] .unit
-- A front row gives and takes the first element, and clearing keeps none.
#guard given "place_front" list [window [u 7] 3] [8] [window [u 8, u 7] 3 2] .unit
#guard given "take_front" list [window [u 7, u 8] 3 2] [] [window [u 8] 3] (u 7)
#guard given "clear" list [slots [7, 8] 3] [] [slots [] 3] .unit
-- The slot at the old length holds the argument, and taking it back gives it.
#guard given "place_back" list [slots [7] 3] [8] [slots [7, 8] 3] .unit
#guard given "take_back" list [slots [7, 8] 3] [] [slots [7] 3] (u 8)
#guard
  let st := callContinuation tables (after "place_back" list [slots [7] 3] [8]) (calling "take_back" list "again" [])
  (owns list).all fun own => gives st 1 (u 8) own (u 99) "agained" == ([some (slots [7] 3)], true)

/-- A window after a call, for the first value of its own. -/
def windowAfter (callee : String) (ty : T) (ws : List Owned) (vals : List Int) (k : Nat := 0) : Option Owned :=
  (owns ty).head?.bind fun own => ((gives (after callee ty ws vals) ws.length .unit own .unit "called").1[k]?).join

-- What a row changes is not said to stay: the capacity after growth, and the
-- element at the index after an insertion.
#guard (windowAfter "grow" T.pair [cell [7, 8] 2] [5]).any fun w => w.at? [0, Layout.cap] != some (u64V 2)
#guard (windowAfter "insert_at" list [slots [7, 8, 9] 5] [1, 4]).any fun w => w.at? [Layout.slots, 1] != some (u 8)
-- A function of the source with the same effect row leaves its window a value of its own.
#guard (owns T.pair).all fun own =>
  gives (after "rewrites" T.pair [cell [7, 8] 2] [5]) 1 .unit own .unit "called" == ([some own], true)

/-! ## Constructions [OP-13]

The step that runs a construction gives its result, and the state after the
call holds that result: for every value of its own the valuation may give it,
the result holds what the construction was given. -/

/-- The constructions the calls below name, each with its const arguments and
the type of its result. -/
def constructions : List (String × List CArg × Ty) :=
  [("box_new", [], boxed Ty.u64), ("array_filled", [.lit 3], Ty.prelude "Array" [Ty.u64] [.lit 3]),
   ("slots_from_array", [.lit 2], slotsTy), ("slots_into_array", [.lit 2], Ty.prelude "Array" [Ty.u64] [.lit 2])]

def built : StateSetting :=
  { tables with
    typed := fun _ _ => true
    rowOp := fun f => (constructions.lookup f).map fun _ => f
    rowWrites := fun _ => []
    rowStored := fun op operands => do
      let (consts, ty) ← constructions.lookup op
      let r ← Prelude.constructionResult (L3.actualCells (Inventory.of []) fun _ => none) op [Ty.u64] consts ty (operands.map (·.2))
      some ([], r) }

/-- What a call of `callee` with `arg` gives where its own result is `other`. -/
def constructed (callee : String) (arg : Owned) (ty resultTy : T) (other : Owned) : Option Owned :=
  let st := ({} : State built).applyAll [.lit "given" arg ty]
  let info : CallInfo built :=
    { callee, site := "call", result := "called", resultTy, values := [("value", "given")]
      ctx := { params := [("value", ty)] }
      contract := { params := ["value"], result := "result", requires := [], ensures := [] } }
  if info.formedIn st then
    contentValue (evalAll built (owning other other) (callContinuation built st info)) "called"
  else none

#guard [cell [] 7, u 9].all fun other => constructed "box_new" (u 5) u64 T.pair other == some (rebox (u 5))
#guard (constructed "box_new" (u 5) u64 T.pair (u 9)).bind (·.at? [0]) == some (u 5)
#guard constructed "array_filled" (u 5) u64 list (u 9) == some (arrV [5, 5, 5])
#guard constructed "slots_from_array" (arrV [7, 8]) list list (u 9) == some (slots [7, 8] 2)
#guard constructed "slots_into_array" (slots [7, 8] 2) list list (u 9) == some (arrV [7, 8])
-- A function that is no construction leaves its result a value of its own.
#guard [cell [] 7, u 9].all fun other => constructed "rebuilt" (u 5) u64 T.pair other == some other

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
