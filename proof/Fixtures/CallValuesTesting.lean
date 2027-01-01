import Fixtures.CallValues

/-!
# A table row's call at places below a root and on several paths (STATE-3, OP-17)

The calls of `CallValues.lean` pass whole roots. Here a reference names the
window of a cell taken out of another window, one of two elements of one
root, or one of two roots by the input a join took. Each wanted content is
written by hand from OP-17's Result value cells: `place_back` puts the very
value it is given in the append slot and `take_back` hands that value over,
`append` moves the source's elements behind the destination's, and a write
through a reference of several paths leaves each root its condition does not
select as it was [STATE-3]. Every content is compared for several values of
what is unknown.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace CallValuesTesting

open HeaderChanges (window cell)
open CallValues (tables slots list unitTy)

/-- `tables` with a window's elements at their slots. -/
def nested : StateSetting :=
  { tables with
    listedLayout := fun _ => none
    toRelSetting := { tables.toRelSetting with
      slot := fun _ w z => do
        let n ← natAt? w [Layout.len]
        guard (0 ≤ z ∧ z < n)
        return z.toNat } }

/-- The call of `op` at `site`, its parameters with their types in order and
the caller's value each receives. -/
def call (op site : String) (args : List (String × T × String)) (resultTy : T := unitTy) : CallInfo nested :=
  let isRef := fun (t : T) => match t with
    | .ref _ => true
    | _ => false
  { callee := op, site, result := site ++ "ed", resultTy
    refs := args.filterMap fun (x, t, v) => if isRef t then some (x, v) else none
    values := args.filterMap fun (x, t, v) => if isRef t then none else some (x, v)
    ctx := { params := args.map fun (x, t, _) => (x, t) }
    contract := { params := args.map (·.1), result := "result", requires := [], ensures := [] } }

/-- The state after a call that is formed. -/
def called (st : State nested) (info : CallInfo nested) : Option (State nested) :=
  if info.formedIn st then some (callContinuation nested st info) else none

/-- What a root holds where what is unknown is `own` and the joins took
`took`. -/
def holds (st : State nested) (root : String) (own : String → Owned) (took : String → Option Nat := fun _ => none) :
    Option Owned :=
  (st.rootVer root).bind <| contentValue <|
    evalAll nested { base := fun _ => none, own := fun x => some (.owned (own x)), took, place := fun r => some (pl r) } st

/-! ## A cell put into a window and taken back

`blocks` has room for two cells. The cell `first`, of capacity `cap` and no
element, is put in and taken back as `last`, and 3 is placed in the window of
`last`. -/

def blocksTy : T := .arr .pair

def takenBack (cap : Nat) : Option (State nested) := do
  let st := ({} : State nested).applyAll
    [.lit "none" (window [] 2) blocksTy, .declare "blocks" "blocks" "none" "blocks start",
     .form "r" "blocks" [] (T.ref blocksTy) none, .lit "first" (cell [] cap) T.pair, .lit "three" (u 3) u64]
  let st ← called st (call "place_back" "put" [("w", T.ref blocksTy, "r"), ("v", T.pair, "first")])
  let st ← called st (call "take_back" "take" [("w", T.ref blocksTy, "r")] T.pair)
  return st.applyAll [.declare "last" "last" "takeed" "last start", .form "t" "last" [.field "inner"] (T.ref list) none]

def filled (cap : Nat) : Option (State nested) :=
  (takenBack cap).bind fun st => called st (call "place_back" "fill" [("w", T.ref list, "t"), ("v", u64, "three")])

/-- What is unknown of the windows of cells, of a cell and of the cell filled
last. -/
def unknowns (k : Int) (x : String) : Owned :=
  if x.startsWith "fill" || x == "takeed" then cell [k] 9 else window [cell [k] 9] 2

#guard ([5, 6] : List Int).all fun k =>
  (takenBack 8).any fun st => holds st "last" (unknowns k) == some (cell [] 8) && holds st "blocks" (unknowns k) == some (window [] 2)
#guard ([5, 6] : List Int).all fun k => (filled 8).any fun st => holds st "last" (unknowns k) == some (cell [3] 8)
-- The control: the cell taken back has the capacity 0 it was given, and the
-- row, which is defined only where there is room, gives nothing in it.
#guard ([5, 6] : List Int).all fun k => (takenBack 0).any fun st => holds st "last" (unknowns k) == some (cell [] 0)
#guard ([5, 6] : List Int).all fun k => (filled 0).any fun st => holds st "last" (unknowns k) == some (cell [k] 9)

/-! ## Two elements of one root -/

/-- `xs` holds two windows, and the call moves elements between them. -/
def between (op : String) (args : List (String × T × String)) : Option (State nested) :=
  called (({} : State nested).applyAll
    [.lit "both" (window [slots [7] 5, slots [8, 9] 4] 2) (T.arr list), .declare "xs" "xs" "both" "xs start",
     .lit "zero" (u 0) u64, .lit "one" (u 1) u64,
     .form "a" "xs" [.index "zero"] (T.ref list) none, .form "b" "xs" [.index "one"] (T.ref list) none])
    (call op "move" args)

def twoOwn (k : Int) (_ : String) : Owned := window [slots [k] 5, slots [k, k] 4] 2

#guard ([5, 6] : List Int).all fun k =>
  (between "append" [("dst", T.ref list, "a"), ("src", T.ref list, "b")]).any fun st =>
    holds st "xs" (twoOwn k) == some (window [slots [7, 8, 9] 5, slots [] 4] 2)
#guard ([5, 6] : List Int).all fun k =>
  (between "append" [("dst", T.ref list, "b"), ("src", T.ref list, "a")]).any fun st =>
    holds st "xs" (twoOwn k) == some (window [slots [] 5, slots [8, 9, 7] 4] 2)
#guard ([5, 6] : List Int).all fun k =>
  (between "split_off" [("src", T.ref list, "b"), ("i", u64, "one"), ("dst", T.ref list, "a")]).any fun st =>
    holds st "xs" (twoOwn k) == some (window [slots [7, 9] 5, slots [8] 4] 2)

/-! ## A reference of two paths -/

/-- `r` names `x` where the join `J` took its input 0 and `y` where it took 1. -/
def forked : State nested :=
  let st := ({} : State nested).applyAll
    [.lit "a" (slots [7] 3) list, .declare "x" "x" "a" "x start", .lit "b" (slots [8, 9] 4) list,
     .declare "y" "y" "b" "y start", .lit "six" (u 6) u64]
  st.addNode "r" (.val (.ref
    [{ cond := [⟨"J", 0⟩], root := "x", ver := "x start", path := [] },
     { cond := [⟨"J", 1⟩], root := "y", ver := "y start", path := [] }])) (T.ref list)

/-- What `x` and `y` hold after the calls of `infos`, by the input taken. -/
def onPaths (infos : List (CallInfo nested)) (k : Int) (i : Nat) : List (Option Owned) :=
  let st := infos.foldl (callContinuation nested) forked
  ["x", "y"].map fun r => holds st r (fun _ => slots [k, k] 7) fun j => if j == "J" then some i else none

def put := call "place_back" "put" [("w", T.ref list, "r"), ("v", u64, "six")]
def drop := call "take_back" "take" [("w", T.ref list, "r")] u64

#guard ([5, 4] : List Int).all fun k =>
  onPaths [put] k 0 == [some (slots [7, 6] 3), some (slots [8, 9] 4)] && onPaths [put] k 1 == [some (slots [7] 3), some (slots [8, 9, 6] 4)]
#guard ([5, 4] : List Int).all fun k =>
  onPaths [drop] k 0 == [some (slots [] 3), some (slots [8, 9] 4)] && onPaths [drop] k 1 == [some (slots [7] 3), some (slots [8] 4)]
-- Putting and taking back on the same path leaves both roots as they were.
#guard ([0, 1] : List Nat).all fun i => onPaths [put, drop] 5 i == [some (slots [7] 3), some (slots [8, 9] 4)]

end CallValuesTesting

end StateCounter
