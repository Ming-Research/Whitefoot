import Fixtures.HeaderFactsTesting
import Fixtures.CallPremisesTesting

/-!
# Windows lengthened more than once, in one branch, and inside other values (#2074)

`KeptFactsTesting.lean` lengthens a window that is a root, once. Here a step is
made twice or in one arm of an `if`, the window is a field or an element of its
root, and an index stands between the two windows of a row. The specification's
WIN-1 and WIN-2 say which slot each part of a window is, OP-17's records which
parts a row writes, and STATE-3 and STATE-4 that every other place stays.
-/

namespace GrownFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all derived)
open StateCounter.CallValues (records paramsOf)
open StateCounter.CallPremisesTesting (formals ops recordRow)
open StateCounter.HeaderChanges (ringTy slotsTy)

/-- The fields of `Pair` here: the windows `inner` and `log`. -/
def rel (ring : Bool) : RelSetting :=
  { HeaderFactsTesting.Windows.rel (if ring then .ring else .plain) with
    field := fun (t : T) f => match t, f with
      | .pair, "inner" => some (0, T.arr u64)
      | .pair, "log" => some (1, T.arr u64)
      | _, _ => none }
/-- Windows, plain or rings, with the operation table's rows. -/
def windows (ring : Bool) : StateSetting :=
  let kind : HeaderFactsTesting.Windows.Kind := if ring then .ring else .plain
  { HeaderFactsTesting.Windows.setting kind (HeaderFactsTesting.Windows.readsOf kind) with
    toRelSetting := rel ring
    -- A plain window selects its offset directly. The ring reads head and capacity.
    rangeCells := if ring then none else some StateCounter.arrayCells
    theoryContra := ObligationProblem.contra (rel ring)
    theorySup := ObligationProblem.sup (rel ring)
    partSteps := fun (t : T) => match t with
      | .pair => [(.field "inner", T.arr u64), (.field "log", T.arr u64)]
      | _ => []
    rowOp := formals.rowOp
    rowRefs := fun f => (paramsOf f).zipIdx.filterMap fun ((x, isRef), i) => if isRef then some (x, i) else none
    rowWrites := fun f => if ops.contains f then recordRow f else stSetting.rowWrites f
    rowSlots := fun _ w sel _ => do
      let n ← natAt? w [Layout.len]
      let c ← natAt? w [Layout.cap]
      let h ← natAt? w [Layout.head]
      let at_ := fun (part : WinPart) => (partOffsets part n c).map fun i => if ring then (h + i) % c else i
      match sel with
      | .all | .window "filled" => some (at_ .filled)
      | .window "next" => some (at_ .next)
      | .window "last" => some (at_ .last)
      | .window "free" => some (at_ .free)
      | _ => none
    rowStored := fun op operands => do
      let (row, _) ← records.lookup op
      let r ← row.eval Layouts.machine (← operands.mapM fun o => match o.1 with
        | .arr _ => some (if ring then ringTy else slotsTy)
        | .int 64 false => some Ty.u64
        | _ => none) (operands.map (·.2))
      some (r.windows, r.result) }

def list : T := T.arr u64
def is (t : Term) (z : Int) : Stated := .rel (eq t (lit z))
/-- `w[a] == z` for each `a` below `top`. -/
def filled (w top : Term) (z : Int) (guards : List Rel := []) : Stated := all "a" top (eq (.index w (n "a")) (lit z)) guards
def entered (ring : Bool) (params : List (String × T × Bool)) (reqs : List Stated) (acts : List (Act (windows ring))) :
    State (windows ring) :=
  (stateAtEntry (windows ring)
    { fn := "f", ctx := {}, params
      contract := { params := params.map (·.1), result := "result", ensures := [], requires := reqs } }).applyAll acts
/-- A call of a row's record, whose parameters stand in the record's order. -/
def step {ring : Bool} (st : State (windows ring)) (f site : String) (refs values : List (String × String))
    (post : List Rel) : State (windows ring) :=
  let declared := (paramsOf f).map (·.1)
  callContinuation (windows ring) st
    { callee := f, values, refs, result := site ++ " got", resultTy := u64, site
      ctx := { params := (paramsOf f).map fun (x, isRef) => (x, if isRef then T.ref list else u64), written := refs.map (·.1) }
      contract := { params := declared, result := "result", requires := []
                    ensures := post.map fun p => { route := none, body := .rel p } } }
/-- `place_back(w: ref, v: x);`. -/
def push {ring : Bool} (ref : String) (st : State (windows ring)) (site : String := "push") : State (windows ring) :=
  step st "place_back" site [("w", ref)] [("v", "vx")]
    [eq (len (deref "w")) (.add (.entry (len (deref "w"))) (lit 1))]
/-- `setSecond(q: r);`, which writes the element `r` refers to. -/
def set {ring : Bool} (st : State (windows ring)) (site : String := "set") : State (windows ring) :=
  callContinuation (windows ring) st
    { callee := "setSecond", values := [], refs := [("q", "re")], ctx := { params := [("q", T.ref u64)], written := ["q"] }
      contract := { params := ["q"], result := "result", requires := [], ensures := [] }
      result := site ++ " got", resultTy := u64, site }
def onBoth (st : (ring : Bool) → State (windows ring)) (g : Stated) : Bool := [false, true].all fun ring => derived (st ring) g
def refused (st : (ring : Bool) → State (windows ring)) (g : Stated) : Bool :=
  [false, true].all fun ring => (st ring).WellFormed && !derived (st ring) g

/-! ## Two steps, and a step in one arm

`v` holds `n` fives, and `r` is `&v[i]`. -/

namespace Root

def before (ring : Bool) : State (windows ring) := entered ring
  [("v", list, false), ("x", u64, false), ("i", u64, false), ("j", u64, false), ("n", u64, false), ("m", u64, false)]
  [.rel (eq (n "n") (len (n "v"))), .rel (lt (n "i") (n "n")), .rel (lt (n "j") (n "n")), .rel (.cmp .ne (n "i") (n "j")),
   filled (n "v") (len (n "v")) 5]
  [.read "vi" "i" [], .read "vx" "x" [], .form "re" "v" [.index "vi"] (T.ref u64) none, .form "rv" "v" [] (T.ref list) none]
def upTo (top : Term) (guards : List Rel := []) : Stated := filled (n "v") top 5 guards
def other : Stated := is (at_ "v" "j") 5
def own : Stated := is (at_ "v" "i") 5
def twice (ring : Bool) : State (windows ring) := push "rv" (push "rv" (before ring) "one") "two"
#guard onBoth twice (upTo (n "n"))
#guard onBoth twice (.rel (eq (len (n "v")) (.add (n "n") (lit 2))))
#guard refused twice (upTo (.add (n "n") (lit 1)))
#guard onBoth (set <| twice ·) other && refused (set <| twice ·) own
/-- `place_back`, `set r^`, `place_back`, `set r^`. -/
def between (ring : Bool) : State (windows ring) := set (push "rv" (set (push "rv" (before ring) "one") "a") "two") "b"
#guard onBoth between other && refused between own
#guard onBoth between (upTo (n "n") [.cmp .ne (n "a") (n "i")])

/-- `if m < 10 { place_back(w: &v, v: x); }`. -/
def once (ring : Bool) : State (windows ring) :=
  let fork := (before ring).applyAll [.read "vm" "m" [], .lit "ten" (u 10) u64, .row "small" "<" ["vm", "ten"] T.bool]
  join (windows ring) "J" fork
    [push "rv" (fork.applyAll [.branch "small" true "then"]), fork.applyAll [.branch "small" false "else"]]
#guard onBoth once (upTo (n "n")) && onBoth once other
#guard refused once (upTo (len (n "v")))
#guard onBoth (set <| once ·) other && refused (set <| once ·) own

/-- `place_back` and then `take_back`, which leaves what was there. -/
def back (ring : Bool) : State (windows ring) := step (push "rv" (before ring)) "take_back" "take" [("w", "rv")] []
  [eq (.add (len (deref "w")) (lit 1)) (.entry (len (deref "w")))]
#guard onBoth back (upTo (n "n")) && onBoth back (upTo (len (n "v")))
#guard onBoth back (.rel (eq (len (n "v")) (n "n")))

end Root

/-! ## Windows that are fields

`s.inner` holds `n` fives and `s.log` holds `m` sevens. -/

namespace Field

def inner : Term := .field (n "s") "inner"
def log : Term := .field (n "s") "log"
def before (ring : Bool) : State (windows ring) := entered ring
  [("s", .pair, false), ("x", u64, false), ("i", u64, false), ("j", u64, false), ("n", u64, false), ("m", u64, false)]
  [.rel (eq (n "n") (len inner)), .rel (eq (n "m") (len log)), .rel (lt (n "i") (n "n")), .rel (lt (n "j") (n "n")),
   .rel (.cmp .ne (n "i") (n "j")), .rel (le (lit 1) (n "m")), filled inner (len inner) 5, filled log (len log) 7]
  [.read "vi" "i" [], .read "vx" "x" [], .lit "one" (u 1) u64, .form "re" "s" [.field "inner", .index "vi"] (T.ref u64) none,
   .form "ri" "s" [.field "inner"] (T.ref list) none, .form "rl" "s" [.field "log"] (T.ref list) none]
def pushed (ring : Bool) : State (windows ring) := push "ri" (before ring)
def logs : List Stated := [filled log (len log) 7, .rel (eq (len log) (n "m"))]
#guard onBoth pushed (filled inner (n "n") 5) && logs.all (onBoth pushed)
#guard refused pushed (filled inner (len inner) 5)
#guard onBoth (set <| pushed ·) (is (.index inner (n "j")) 5) && refused (set <| pushed ·) (is (.index inner (n "i")) 5)
#guard logs.all (onBoth (set <| pushed ·))
/-- `split_off(src: &s.log, i: 1, dst: &s.inner);`, whose index is an operand
between the two windows. -/
def split (ring : Bool) : State (windows ring) := step (before ring) "split_off" "split" [("src", "rl"), ("dst", "ri")] [("i", "one")]
  [eq (len (deref "src")) (n "i"), .cmp .ge (len (deref "dst")) (.entry (len (deref "dst")))]
#guard onBoth split (filled inner (n "n") 5)
#guard onBoth split (is (len log) 1)
#guard refused split (filled inner (len inner) 5)
#guard refused split (filled log (n "m") 7 [lt (n "a") (len log)])

end Field

/-! ## A window that is an element: `place_back(w: &rows[i], v: x);` -/

namespace Element

def row (x : String) : Term := at_ "rows" x
def before : State (windows false) := entered false
  [("rows", .arr list, false), ("x", u64, false), ("i", u64, false), ("j", u64, false), ("n", u64, false)]
  [.rel (lt (n "i") (len (n "rows"))), .rel (lt (n "j") (len (n "rows"))), .rel (.cmp .ne (n "i") (n "j")),
   .rel (eq (n "n") (len (row "i"))), is (len (n "rows")) 9, is (len (row "j")) 4, filled (row "i") (len (row "i")) 5,
   filled (row "j") (len (row "j")) 7]
  [.read "vi" "i" [], .read "vx" "x" [], .form "rr" "rows" [.index "vi"] (T.ref list) none]
def pushed : State (windows false) := push "rr" before
#guard derived pushed (is (len (n "rows")) 9)
#guard derived pushed (is (len (row "j")) 4)
#guard derived pushed (filled (row "j") (len (row "j")) 7)
-- The window's own elements stay, and nothing is said of the one placed last.
#guard derived before (filled (row "i") (n "n") 5)
#guard derived pushed (filled (row "i") (n "n") 5)
#guard !derived pushed (filled (row "i") (len (row "i")) 5)
#guard !derived pushed (filled (row "i") (n "n") 7)
-- `take_back` removes the last element, so the others alone stay.
def popped : State (windows false) := step before "take_back" "pop" [("w", "rr")] []
  [eq (.add (len (deref "w")) (lit 1)) (.entry (len (deref "w")))]
#guard popped.WellFormed && derived popped (filled (row "i") (len (row "i")) 5)
#guard derived popped (filled (row "j") (len (row "j")) 7)
-- REL-4 restricts the conclusion to existing slots. The old endpoint
-- still covers all survivors, but it no longer bounds an actual read.
#guard derived popped (filled (row "i") (n "n") 5)
#guard !derived popped (filled (row "i") (n "n") 7)
def readsThrough (top : Term) : Bool :=
  ObligationProblem.derives popped (.scopedDefined .localInvariant 0
    [{ var := "a", lo := lit 0, hi := top }] (.index (row "i") (n "a")))
#guard readsThrough (len (row "i")) && !readsThrough (n "n")

end Element

end GrownFactsTesting
