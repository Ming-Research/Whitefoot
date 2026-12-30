import Fixtures.CallValues
import Fixtures.PreludeCallsTesting

/-!
# The premises of a table row's call and of an exchange (STATE-3, OP-11, OP-17)

`CallReturned` asks two things of a call of a table row: that the call ran as
the row's cells say (`rowExecuted`), and that the row gives at the versions'
operands what it gives at the store's (`rowAgrees`). The supplied code of each
storage row is run here, what it leaves is compared with contents written by
hand from the row's cells, and the first premise is asked of that pair of
stores. The second is asked of calls on a formal's window whose version and
store differ in a slot. The last part takes the acts of an exchange of two
elements one after another, in a function that writes the filled slots alone.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace CallPremises

open HeaderChanges (window cell slotsTy ringTy)
open CallValues (tables paramsOf resultOf slots list unitTy rowGives)
open PreludeCallsTesting (exec borrow value word here)

/-! ## The supplied code of each storage row -/

/-- A row's parameters in order, each with whether it is a reference and its
position among the parameters of its kind. -/
def places (op : String) : List (String × Bool × Nat) :=
  let ps := paramsOf op
  ps.zipIdx.map fun ((x, isRef), i) => (x, isRef, (ps.take i).countP (·.2 == isRef))

/-- Whether the supplied code of `op` leaves the windows `want` and returns
`out`, and the premise on the execution holds of the run and of no other
store after it or result. -/
def ran (op : String) (types : List Ty) (ty : T) (ws : List Owned) (vals : List Nat) (want : List Owned)
    (out : Owned) : Bool :=
  let named := ws.zipIdx.map fun (w, k) => (s!"w{k}", w)
  let args := (places op).map fun (_, isRef, k) => if isRef then borrow s!"w{k}" else value (word (vals.getD k 0))
  let params : List (RootEntry tables.toRelSetting) := (places op).map fun (x, isRef, k) =>
    if isRef then { name := x, root := rootOf x, held := .ref (here s!"w{k}"), ty := T.ref ty }
    else { name := x, root := rootOf x, held := .owned (word (vals.getD k 0)), ty := u64 }
  let result := fun (r : Owned) =>
    ({ name := "result", root := rootOf "result", held := .owned r, ty := resultOf op } : RootEntry tables.toRelSetting)
  let holding := fun (s : Store) (vs : List Owned) =>
    vs.zipIdx.foldl (fun (s : Store) (w, k) => s.setRoot (here s!"w{k}").root (some (.owned w))) s
  (exec op types named args).any fun (r, m) =>
    let before := holding m.store ws
    (named.map fun (n, _) => m.store.get? (here n)) == want.map (fun w => some (.owned w)) && r == out &&
      rowExecuted tables op params (result r) before m.store &&
      !rowExecuted tables op params (result r) before before &&
      !rowExecuted tables op params (result (u 77)) before m.store &&
      (want.length != 2 || !rowExecuted tables op params (result r) before (holding m.store want.reverse))

#guard ran "place_back" [slotsTy, Ty.u64] list [slots [7] 3] [8] [slots [7, 8] 3] .unit
#guard ran "take_back" [slotsTy, Ty.u64] list [slots [7, 8] 3] [] [slots [7] 3] (u 8)
#guard ran "insert_at" [slotsTy, Ty.u64] list [slots [7, 8, 9] 5] [1, 4] [slots [7, 4, 8, 9] 5] .unit
#guard ran "remove_at" [slotsTy, Ty.u64] list [slots [7, 8, 9] 5] [1] [slots [7, 9] 5] (u 8)
#guard ran "append" [slotsTy, slotsTy] list [slots [7] 5, slots [8, 9] 3] [] [slots [7, 8, 9] 5, slots [] 3] .unit
#guard ran "split_off" [slotsTy, slotsTy] list [slots [7, 8, 9] 5, slots [4] 6] [1] [slots [7] 5, slots [4, 8, 9] 6] .unit
#guard ran "grow" [Ty.u64] T.pair [cell [7, 8] 2] [5] [cell [7, 8] 5] .unit
#guard ran "grow_paged" [Ty.u64] T.pair [cell [7, 8] 2] [5] [cell [7, 8] 5] .unit
#guard ran "place_front" [ringTy, Ty.u64] list [window [u 7] 3] [8] [window [u 8, u 7] 3 2] .unit
#guard ran "take_front" [ringTy, Ty.u64] list [window [u 7, u 8] 3 2] [] [window [u 8] 3] (u 7)
#guard ran "clear" [slotsTy, Ty.u64] list [slots [7, 8] 3] [] [slots [] 3] .unit

/-! ## A version that differs from the store in a slot -/

/-- The places a record writes: the length, with the slot past the last
element for a placement and the last one for a taking. -/
def rowOn (x op : String) : List (String × RowRegion) :=
  [(x, { path := [], selection := .measure "len" }),
   (x, { path := [], selection := .window (if op == "place_back" then "append" else "last") })]

/-- The setting of `tables` with these rows for the two records and for the
functions `in place_back` and `in take_back`, which call them with their own
parameter. A version may have a slot with no value among its elements. -/
def formals : StateSetting :=
  { tables with
    typed := fun w t => match t with
      | .arr _ => w.tag?.isSome
      | _ => tables.typed w t
    rowWrites := fun f => (["place_back", "take_back"].findSome? fun op =>
      if f == op then some (rowOn "w" op) else if f == "in " ++ op then some (rowOn "p" op) else none).getD []
    rowSlots := fun _ w sel _ => (natAt? w [Layout.len]).bind fun n => match sel with
      | .window "append" => some [n]
      | .window "last" => if n == 0 then none else some [n - 1]
      | .window "filled" => some (List.range n)
      | _ => none }

/-- The state of the function `in op` at its first call. It observes what it
writes and nothing else of its parameter. -/
def entered (op : String) : State formals :=
  let sig : EntrySig formals :=
    { fn := "in " ++ op, params := [("p", T.ref list, true)], ctx := { params := [("p", T.ref list)] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }
  let st := (entryRoots formals sig).perform (.lit "v0" (u 4) u64)
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [] }) }

def info (op : String) : CallInfo formals :=
  let ps := paramsOf op
  { callee := op, site := "call", result := "called", resultTy := resultOf op, refs := [("w", "&p")],
    values := (ps.filter (!·.2)).map fun (x, _) => (x, "v0")
    ctx := { params := ps.map fun (x, isRef) => (x, if isRef then T.ref list else u64) }
    contract := { params := ps.map (·.1), result := "result", requires := [], ensures := [] } }

/-- An arrival whose window is `w`. -/
def arrival (w : Owned) : ArrivalAt formals :=
  let s := storeOf [("xs", .owned w), ("p", .ref (pl "xs"))]
  { store := s, entry := s, history := [rootOf "p"], took := fun _ => none,
    place := fun x => some (pl (if x == "p^" then "xs" else x)) }

/-- The valuation that gives the referent's version at entry `w`, each version
a call makes `post` and the call's result `out`. -/
def valued (w post out : Owned) : SValuation :=
  { base := fun _ => some w, own := fun x => some (.owned (if x == "called" then out else post)),
    took := fun _ => none, place := (arrival w).place }

/-- The state at the call, whose referent has a version of its own since the
entry. The entry version is what the store held there. -/
def calling (op : String) : State formals := ((entered op).addNode "p1" (.ver .base) list).setRoot "p^" "p1"

/-- What the premises of the call's return, the comparison of what the row
gives, and the cover of the returned arrival by the new state, are. -/
structure Judged where
  premises : Bool
  agrees : Bool
  covers : Bool
  deriving DecidableEq

/-- The call of `op` on the window `w`, which leaves `post` and returns `out`,
where the version holds `version`. -/
def judged (op : String) (version w post out : Owned) : Judged :=
  let st := calling op
  let a := arrival w
  let a' : ArrivalAt formals := { a with store := a.store.setRoot (rootOf "xs") (some (.owned post)) }
  let v := { valued w post out with base := fun x => some (if x == "p1" then version else w) }
  let params : List (RootEntry formals.toRelSetting) := (paramsOf op).map fun (x, isRef) =>
    if isRef then { name := x, root := rootOf x, held := .ref (pl "xs"), ty := T.ref list }
    else { name := x, root := rootOf x, held := .owned (u 4), ty := u64 }
  let result : RootEntry formals.toRelSetting :=
    { name := "result", root := rootOf "result", held := .owned out, ty := resultOf op }
  let agrees := rowAgrees formals st (info op) v a a' params
  { premises := CallWriteGaps.returned st (info op) v a a' && callCompared formals st (info op) v a.store params &&
      rowExecuted formals op params result a.store a'.store && agrees
    agrees
    covers := WriteGaps.coveredBy (callValued formals st (info op)) a' v &&
      contentValue (evalAll formals v (callReadMap formals st (info op)).1) "called" == some out }

/-- The slots of `es`, one of them with no element where `es` has none there. -/
def holed (es : List (Option Int)) (cap : Nat) : Owned :=
  .agg false 0 (Parts.ofList [some (u64V es.length), some (u64V cap), some (u64V 0),
    some (.agg false 0 (Parts.ofList (es.map (·.map u) ++ List.replicate (cap - es.length) none)))])

#guard holed [some 7, some 8] 3 == slots [7, 8] 3
-- The first slot is observed neither before nor after the call, and the
-- returned element is the store's.
#guard judged "take_back" (slots [5, 8, 9] 4) (slots [7, 8, 9] 4) (slots [7, 8] 4) (u 9) == ⟨true, true, true⟩
#guard judged "place_back" (slots [5, 8] 4) (slots [7, 8] 4) (slots [7, 8, 4] 4) .unit == ⟨true, true, true⟩
-- The row gives nothing where the version has no element in that slot: the
-- places it writes and its result then keep values of their own.
#guard (rowGives "take_back" [(list, holed [none, some 8, some 9] 4)]).isNone
#guard judged "take_back" (holed [none, some 8, some 9] 4) (slots [7, 8, 9] 4) (slots [7, 8] 4) (u 9) == ⟨true, true, true⟩
-- The taking brings the middle slot into view, where the two differ.
#guard judged "take_back" (slots [7, 5, 9] 4) (slots [7, 8, 9] 4) (slots [7, 8] 4) (u 9) == ⟨false, false, false⟩
-- The returned element differs, or the store after the call is not the row's.
#guard !(judged "take_back" (slots [7, 8, 5] 4) (slots [7, 8, 9] 4) (slots [7, 8] 4) (u 9)).agrees
#guard !(judged "take_back" (slots [7, 8, 9] 4) (slots [7, 8, 9] 4) (slots [7, 5] 4) (u 9)).premises
#guard !(judged "place_back" (slots [7, 8] 4) (slots [7, 8] 4) (slots [7, 8, 5] 4) .unit).premises

/-! ## An exchange of two elements in a function that writes the filled slots -/

/-- The window's elements lie at their slots, and `swaps` writes each filled
slot of its parameter `p`, and not the window as a whole. -/
def elements (writes : Bool) : StateSetting :=
  { tables with
    listedLayout := fun _ => none
    toRelSetting := { tables.toRelSetting with
      slot := fun _ w z => do
        let n ← natAt? w [Layout.len]
        guard (0 ≤ z ∧ z < n)
        return z.toNat }
    rowWrites := fun f => if writes && f == "swaps" then [("p", { path := [], selection := .all })] else []
    rowSlots := fun _ w sel _ => (natAt? w [Layout.len]).bind fun n => if sel == .all then some (List.range n) else none }

def atEntry (writes : Bool) : State (elements writes) :=
  let sig : EntrySig (elements writes) :=
    { fn := "swaps", params := [("p", T.ref list, true), ("i", u64, false), ("j", u64, false)],
      ctx := { params := [("p", T.ref list), ("i", u64), ("j", u64)] },
      contract := { params := ["p", "i", "j"], result := "out", ensures := [], requires := [] } }
  let st := entryRoots (elements writes) sig
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [] }) }

/-- The trees of `p^[x]`. -/
def element (x : String) : Tree :=
  .node "place" [.node "pbase" [wordLeaf "p"], .node "psuffix" [wordLeaf "^"],
    .node "psuffix" [wordLeaf "[", .node "atom" [.node "place" [.node "pbase" [wordLeaf x]]], wordLeaf "]"]]

/-- The acts of `swap(first: &p^[i], second: &p^[j])` in `swaps`. -/
def exchange (writes : Bool) : List (Act (elements writes)) :=
  let rd : ActReads (elements writes) :=
    { names := [("p", "p"), ("i", "i"), ("j", "j")], referent := fun r => if r == "p" then some "p^" else none,
      litTy := fun w => if w == .unit then some unitTy else none, exprTy := fun _ => none }
  ((exchangeActs rd 20 "value" (element "i") (element "j")).map (·.1)).getD []

/-- The arrival after one act of the exchange, taken as `ActTaken` asks, with
its valuation: a read of what no version gives takes the store's value
(`independentRead`), and a write goes to the place of the one path its
reference has. -/
def takes {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Act σ → Option (ArrivalAt σ × SValuation)
  | .read name root path =>
    if st.versionRead root path then some (a, v)
    else
      let v' := v.supply [(name, (formalPlace σ st v a root path).bind a.store.get?)]
      if independentRead σ st v' a name root path then some (a, v') else none
  | .lit .. => some (a, v)
  | .through ref place (.value y) ver =>
    match (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) with
    | [t] => do
      guard (referenceValid st a v ref)
      let p ← throughPlace σ st v a.store ref t place
      let s ← a.store.put p (contentIn (evalAll σ v st) (st.canon y))
      let a' : ArrivalAt σ := { a with store := s }
      guard (attributedWrite st a t.root p true && placeApart st a t.root p &&
        storeTyped σ (st.perform (.through ref place (.value y) ver)) a' &&
        historyAfter st a a' p (contentIn (evalAll σ v st) (st.canon y)) (.write p))
      return (a', v)
    | _ => none
  | _ => none

/-- One act of the exchange, formed and taken, after which the state covers
the arrival. -/
def taken {σ : StateSetting} (x : State σ × ArrivalAt σ × SValuation) (act : Act σ) :
    Option (State σ × ArrivalAt σ × SValuation) := do
  guard (act.formedIn x.1)
  let y ← takes x.1 x.2.1 x.2.2 act
  let next := x.1.perform act
  guard (WriteGaps.coveredBy next y.1 y.2)
  return (next, y)

/-- `swaps` at its first point, with the elements 7, 8 and 9 and the indices
`i` and `j`. -/
def exchanging (i j : Int) (writes : Bool := true) : State (elements writes) × ArrivalAt (elements writes) × SValuation :=
  let w := slots [7, 8, 9] 4
  let s := storeOf [("xs", .owned w), ("p", .ref (pl "xs")), ("i", .owned (u i)), ("j", .owned (u j))]
  let a : ArrivalAt (elements writes) :=
    { store := s, entry := s, history := [rootOf "p"], took := fun _ => none,
      place := fun x => some (pl (if x == "p^" then "xs" else x)) }
  let v : SValuation :=
    { base := fun x => if x == entryVerName "p^" then some w else if x == entryVerName "i" then some (u i)
        else if x == entryVerName "j" then some (u j) else none
      own := fun _ => none, took := a.took, place := a.place }
  (atEntry writes, a, v)

/-- The window the exchange of the elements at `i` and `j` leaves of the
elements 7, 8 and 9, where each of its acts is taken. -/
def exchanged (i j : Int) (writes : Bool := true) : Option Held := do
  let (st, a, v) := exchanging i j writes
  guard (st.WellFormed && WriteGaps.coveredBy st a v)
  guard ((exchange writes).countP (fun | .through .. => true | _ => false) == 2)
  let (_, a', _) ← (exchange writes).foldlM taken (st, a, v)
  a'.store.get? (pl "xs")

#guard exchanged 0 2 == some (.owned (slots [9, 8, 7] 4))
-- Two equal indices name one element, which keeps its value [OP-11].
#guard exchanged 1 1 == some (.owned (slots [7, 8, 9] 4))
-- An index past the length names no element, and without the row's entry the
-- writes have no authority.
#guard (exchanged 0 3).isNone && (exchanged 0 2 (writes := false)).isNone

end CallPremises

end StateCounter
