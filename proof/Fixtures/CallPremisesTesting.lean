import Fixtures.CallPremises

/-!
# The premises of a call of each storage row on formals' windows (STATE-3, OP-17, PRE-1)

`CallPremises.lean` asks the premises of `CallReturned` of `take_back` and
`place_back` on a formal's window. Here every storage row is called on the
windows of the caller's own reference parameters, under the effect row its
record declares in PRE-1 (`spec/next/kernel-appendix.md`), which the caller's
row repeats. The windows after each call are written by hand from OP-17's
Result value cells. `append` and `split_off` declare of their destination its
free slots and its length alone, so its version may differ from the store in a
slot that is filled already. The premises must hold of such a call, or the
theorems would say nothing of a lawful run.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace CallPremisesTesting

open HeaderChanges (window cell)
open CallValues (tables paramsOf resultOf slots list)
open CallPremises (places Judged)

def ops : List String :=
  ["place_back", "take_back", "insert_at", "remove_at", "append", "split_off", "grow", "grow_paged", "place_front", "take_front", "clear"]

/-- A row's reference parameters, in order. -/
def refsOf (op : String) : List String := ((paramsOf op).filter (·.2)).map (·.1)

/-- The effect row of a record, over the names `x` and `y` of its reference
parameters in order [PRE-1]. -/
def rowOf (op x y : String) : List (String × RowRegion) :=
  let filled := fun (r : String) => ((r, { path := [], selection := .all }) : String × RowRegion)
  let part := fun (r w : String) => ((r, { path := [], selection := .window w }) : String × RowRegion)
  let length := fun (r : String) => ((r, { path := [], selection := .measure "len" }) : String × RowRegion)
  match op with
  | "place_back" => [part x "next", length x]
  | "take_back" => [part x "last", length x]
  | "insert_at" => [filled x, part x "next", length x]
  | "remove_at" | "clear" => [filled x, length x]
  | "append" => [part x "free", length x, filled y, length y]
  | "split_off" => [filled x, length x, part y "free", length y]
  | _ => [(x, { path := [] })]

/-- A record's own row. -/
def recordRow (op : String) : List (String × RowRegion) :=
  let rs := refsOf op
  rowOf op (rs.headD "") (rs.getD 1 "")

/-- The setting of `tables` with each record's row, and with the function
`in op` for each record, whose parameters `p` and `q` it passes on. -/
def formals : StateSetting :=
  { tables with
    rowWrites := fun f => match ops.find? fun op => f == "in " ++ op with
      | some op => rowOf op "p" "q"
      | none => if ops.contains f then recordRow f else []
    rowSlots := fun _ w sel _ => do
      let n ← natAt? w [Layout.len]
      let c ← natAt? w [Layout.cap]
      match sel with
      | .all | .window "filled" => some (List.range n)
      | .window "next" => some (if n < c then [n] else [])
      | .window "last" => some (if n == 0 then [] else [n - 1])
      | .window "free" => some (List.range' n (c - n))
      | _ => none }

def windowTy (op : String) : T := if op == "grow" || op == "grow_paged" then T.pair else list

/-- The caller's parameters for `op`. -/
def namesOf (op : String) : List String := ((refsOf op).zip ["p", "q"]).map (·.2)

/-- The state of `in op` at the call: each parameter's referent has a version
of its own since the entry, and the function reads nothing else of it. -/
def entered (op : String) (vals : List Int) : State formals :=
  let ty := windowTy op
  let sig : EntrySig formals :=
    { fn := "in " ++ op, params := (namesOf op).map fun x => (x, T.ref ty, true)
      ctx := { params := (namesOf op).map fun x => (x, T.ref ty) }
      contract := { params := namesOf op, result := "out", ensures := [], requires := [] } }
  let st := (entryRoots formals sig).applyAll (vals.zipIdx.map fun (z, k) => .lit s!"v{k}" (u z) u64)
  let st := { st with known := st.known.map fun (r, d) => (r, { d with reads := [] }) }
  (namesOf op).foldl (fun (st : State formals) x => (st.addNode (x ++ "1") (.ver .base) ty).setRoot (x ++ "^") (x ++ "1")) st

def info (op : String) : CallInfo formals :=
  let ps := paramsOf op
  { callee := op, site := "call", result := "called", resultTy := resultOf op
    refs := (refsOf op).zip ["&p", "&q"]
    values := ((ps.filter (!·.2)).map (·.1)).zip ["v0", "v1"]
    ctx := { params := ps.map fun (x, isRef) => (x, if isRef then T.ref (windowTy op) else u64) }
    contract := { params := ps.map (·.1), result := "result", requires := [], ensures := [] } }

def rooms : List String := ["xs", "ys"]

def arrival (op : String) (ws : List Owned) : ArrivalAt formals :=
  let s := storeOf ((rooms.zip ws).map (fun (r, w) => (r, Held.owned w)) ++ (namesOf op).zip (rooms.map fun r => .ref (pl r)))
  { store := s, entry := s, history := (namesOf op).map rootOf, took := fun _ => none,
    place := fun x => some (pl (if x == "p^" then "xs" else if x == "q^" then "ys" else x)) }

/-- The valuation of the call: the versions before it are `versions`, those at
entry the store's `ws`, and each version the call makes is what the store
after it, `posts`, holds of the version's root. -/
def valued (op : String) (versions ws posts : List Owned) (out : Owned) : SValuation :=
  { base := fun x => if x == "p1" then versions[0]? else if x == "q1" then versions[1]?
      else if x == entryVerName "q^" then ws[1]? else ws[0]?
    own := fun x =>
      if x == "called" then some (.owned out)
      else (((recordRow op).zipIdx.find? fun (_, i) => x.startsWith s!"call write {i}").bind fun ((r, _), _) =>
        posts[(refsOf op).idxOf r]?).map Held.owned
    took := fun _ => none, place := (arrival op ws).place }

/-- The call of `op` with the values `vals`, whose windows are `ws` in the
store and `versions` in the state, which leaves `posts` and returns `out`. -/
def judged (op : String) (vals : List Int) (versions ws posts : List Owned) (out : Owned := .unit) : Judged :=
  let st := entered op vals
  let a := arrival op ws
  let a' : ArrivalAt formals :=
    { a with store := (rooms.zip posts).foldl (fun (s : Store) (r, w) => s.setRoot (rootOf r) (some (.owned w))) a.store }
  let v := valued op versions ws posts out
  let params : List (RootEntry formals.toRelSetting) := (places op).map fun (x, isRef, k) =>
    if isRef then { name := x, root := rootOf x, held := .ref (pl (rooms.getD k "")), ty := T.ref (windowTy op) }
    else { name := x, root := rootOf x, held := .owned (u (vals.getD k 0)), ty := u64 }
  let result : RootEntry formals.toRelSetting :=
    { name := "result", root := rootOf "result", held := .owned out, ty := resultOf op }
  let agrees := rowAgrees formals st (info op) v a a' params
  { premises := CallWriteGaps.returned st (info op) v a a' && callCompared formals st (info op) v a.store params &&
      rowExecuted formals op params result a.store a'.store && agrees
    agrees
    covers := WriteGaps.coveredBy (callValued formals st (info op)) a' v &&
      contentValue (evalAll formals v (callReadMap formals st (info op)).1) "called" == some out }

/-- A call whose versions are the store's. -/
def alike (op : String) (vals : List Int) (ws posts : List Owned) (out : Owned := .unit) : Judged :=
  judged op vals ws ws posts out

/-- The calls of every row, each with the values and windows it is given and
the windows and result it leaves. -/
def lawful : List (String × Judged) := [
  ("place_back", alike "place_back" [4] [slots [7, 8] 4] [slots [7, 8, 4] 4]),
  ("place_back that fills", alike "place_back" [4] [slots [7, 8] 3] [slots [7, 8, 4] 3]),
  ("take_back", alike "take_back" [] [slots [7, 8, 9] 4] [slots [7, 8] 4] (u 9)),
  ("take_back of the only element", alike "take_back" [] [slots [7] 4] [slots [] 4] (u 7)),
  ("insert_at", alike "insert_at" [1, 4] [slots [7, 8, 9] 5] [slots [7, 4, 8, 9] 5]),
  ("insert_at the end", alike "insert_at" [3, 4] [slots [7, 8, 9] 5] [slots [7, 8, 9, 4] 5]),
  ("remove_at", alike "remove_at" [1] [slots [7, 8, 9] 5] [slots [7, 9] 5] (u 8)),
  ("append", alike "append" [] [slots [7] 5, slots [8, 9] 3] [slots [7, 8, 9] 5, slots [] 3]),
  ("append of nothing", alike "append" [] [slots [7] 5, slots [] 3] [slots [7] 5, slots [] 3]),
  ("split_off", alike "split_off" [1] [slots [7, 8, 9] 5, slots [4] 6] [slots [7] 5, slots [4, 8, 9] 6]),
  ("split_off at the length", alike "split_off" [3] [slots [7, 8, 9] 5, slots [4] 6] [slots [7, 8, 9] 5, slots [4] 6]),
  ("grow", alike "grow" [5] [cell [7, 8] 2] [cell [7, 8] 5]),
  ("grow to the capacity it has", alike "grow" [2] [cell [7, 8] 2] [cell [7, 8] 2]),
  ("grow_paged", alike "grow_paged" [5] [cell [7, 8] 2] [cell [7, 8] 5]),
  ("place_front at head 0", alike "place_front" [8] [window [u 7] 3] [window [u 8, u 7] 3 2]),
  ("take_front that wraps", alike "take_front" [] [window [u 7, u 8] 3 2] [window [u 8] 3] (u 7)),
  ("clear", alike "clear" [] [slots [7, 8] 3] [slots [] 3]),
  -- The destination's filled slot is observed neither before nor after.
  ("append, the destination's element unlike", judged "append" [] [slots [5] 5, slots [8, 9] 3] [slots [7] 5, slots [8, 9] 3]
    [slots [7, 8, 9] 5, slots [] 3]),
  ("split_off, the destination's element unlike", judged "split_off" [1] [slots [7, 8, 9] 5, slots [5] 6]
    [slots [7, 8, 9] 5, slots [4] 6] [slots [7] 5, slots [4, 8, 9] 6])]

#eval show IO Unit from do
  let bad := lawful.filterMap fun (what, j) =>
    if j == ⟨true, true, true⟩ then none else some s!"{what}: premises {j.premises}, agrees {j.agrees}, covers {j.covers}"
  unless bad.isEmpty do throw (IO.userError ("lawful calls: " ++ " | ".intercalate bad))

/-- Calls that leave another window than the row's cells say, each otherwise
one of `lawful`. -/
def unlawful : List (String × Judged) := [
  ("append in the other order", alike "append" [] [slots [7] 5, slots [8, 9] 3] [slots [7, 9, 8] 5, slots [] 3]),
  ("append that keeps the source", alike "append" [] [slots [7] 5, slots [8, 9] 3] [slots [7, 8, 9] 5, slots [8, 9] 3]),
  ("split_off one lower", alike "split_off" [1] [slots [7, 8, 9] 5, slots [4] 6] [slots [] 5, slots [4, 7, 8, 9] 6]),
  ("grow that loses an element", alike "grow" [5] [cell [7, 8] 2] [cell [7] 5]),
  ("grow to another capacity", alike "grow" [5] [cell [7, 8] 2] [cell [7, 8] 4]),
  ("place_front that keeps the head", alike "place_front" [8] [window [u 7] 3] [window [u 8, u 7] 3]),
  ("take_front of the last", alike "take_front" [] [window [u 7, u 8] 3 2] [window [u 7] 3 2] (u 8)),
  ("remove_at that returns another", alike "remove_at" [1] [slots [7, 8, 9] 5] [slots [7, 9] 5] (u 9)),
  ("clear that keeps one", alike "clear" [] [slots [7, 8] 3] [slots [7] 3])]

#eval show IO Unit from do
  let bad := unlawful.filterMap fun (what, j) => if j.premises then some what else none
  unless bad.isEmpty do throw (IO.userError ("unlawful calls whose premises hold: " ++ " | ".intercalate bad))

end CallPremisesTesting

end StateCounter
