import Fixtures.HeaderFactsTesting

/-!
# More steps through a range, a rebound reference and an element of one (#2074)

`KeptFactsTesting.lean` takes one range of an array, one call and one element
type. Here two ranges meet at a join, endpoints are values, a range is taken of
another or through a reference to the array, the elements have fields, and a step
is made twice. What each obligation should be is read from the draft
specification: REF-4 says which elements a range has, STATE-3 that a step keeps
every place it does not write and that a write through a reference of several
targets changes the one selected, STATE-5 what a header keeps, and OWN-1 and
WIN-3 that no element of a range is without a value. `limit` marks one that
follows and is not derived, as in `KeptFactsTesting.lean`.
-/

namespace RangeFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all derived limit)

/-- The arrays' cells, by which the slot of an offset is that offset. -/
def cells : TypeCells T where
  copy _ := false
  dropStatus _ := .unavailable
  fields _ := []
  variants _ := []
  elem := tElement
  window _ := false
  subscript _ := { injective := true, reads := false, slot := fun _ _ i => i }
  rangeKind t := (tElement t).map fun _ => .contiguous
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive _ := false
  releaseAction _ := false
  word := u64
abbrev runs : StateSetting := { stSetting with rangeCells := some cells }
abbrev Runs := State runs

def is (t : Term) (z : Int) : Stated := .rel (eq t (lit z))
def entered (params : List (String × T × Bool)) (reqs : List Stated) (ranges : List (String × RangeMode) := []) : Runs :=
  stateAtEntry runs
    { fn := "f", params, ctx := {}, ranges
      contract := { params := params.map (·.1), result := "result", requires := reqs, ensures := [] } }
/-- The constants `c0` to `c9`. -/
def consts : List (Act runs) := (List.range 10).map fun (k : Nat) => .lit s!"c{k}" (u (Int.ofNat k)) u64
/-- `&root path[lo..hi]`, of `count` elements. -/
def cut (name root : String) (path : SPath) (lo hi : String) (count : Term) (el : T := u64) : Act runs :=
  .formRange name (name ++ " size") root path (.ref (.arr el)) (.interval .contiguous lo hi none) count
/-- `&ref^[lo..hi]`. -/
def slice (name ref lo hi : String) (count : Int) (el : T := u64) : Act runs :=
  .slice name (name ++ " size") ref .contiguous lo hi (.ref (.arr el)) (lit count)
/-- A call through `ref`, whose row writes `p` as the callee's says. -/
def call (st : Runs) (callee p ref : String) (ty : T) (site : String := "call") : Runs :=
  callContinuation runs st
    { callee, values := [], refs := [(p, ref)], ctx := { params := [(p, .ref ty)], written := [p] },
      contract := { params := [p], result := "result", requires := [], ensures := [] },
      result := site ++ " got", resultTy := u64, site }
/-- `setSecond(q: ref);`, which may write each element. -/
def fill (st : Runs) (ref : String) (site : String := "call") : Runs := call st "setSecond" "q" ref (.arr u64) site
/-- `if m < 10 { yes } else { no }`. -/
def ite (fork : Runs) (yes no : List (Act runs)) : Runs :=
  let fork := fork.applyAll [.read "vm" "m" [], .lit "ten" (u 10) u64, .row "small" "<" ["vm", "ten"] T.bool]
  join runs "J" fork
    [fork.applyAll (.branch "small" true "then" :: yes), fork.applyAll (.branch "small" false "else" :: no)]

/-! ## The elements of one array

`xs` has nine elements, each at most 5. -/

def xs : Runs := (entered [("xs", .arr u64, false), ("m", u64, false)]
  [is (len (n "xs")) 9, all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5))]).applyAll consts
def element (x : String) (z : Int) : Term := .index (n x) (lit z)
/-- The elements whose bound is known, where the length is. -/
def known (st : Runs) (x : String := "xs") (z : Int := 5) : List Nat :=
  if derived st (is (len (n x)) 9) then (List.range 9).filter fun (i : Nat) => derived st (.rel (le (element x i) (lit z)))
  else []
def but (is : List Nat) : List Nat := (List.range 9).filter fun i => !is.contains i


/-- `&xs[2..2]` has no element, `&xs[0..9]` each. -/
def whole (lo hi : String) (count : Int) : Runs := fill (xs.applyAll [cut "rs" "xs" [] lo hi (lit count)]) "rs"

/-- Two ranges, one call through each, and an element set between. -/
def pair : Runs := xs.applyAll [cut "ra" "xs" [] "c0" "c2" (lit 2), cut "rb" "xs" [] "c5" "c7" (lit 2)]

/-- `let s = &xs[1..7]; let t = &s[1..5]; let w = &t[2..3];`, element 4. -/
def nested : Runs := xs.applyAll [cut "rs" "xs" [] "c1" "c7" (lit 6), slice "rt" "rs" "c1" "c5" 4, slice "rw" "rt" "c2" "c3" 1]
/-- `set w^[0] = 9;` and `set t^[3] = 9;`. -/
def put (ref at_ : String) : Runs := nested.applyAll [.through ref [.index at_] (.value "c9") "x1"]

/-! ### Two ranges at a join -/

/-- `let s = if m < 10 { &xs[0..2] } else { &xs[5..7] };`. -/
def either : Runs := (ite xs
  [cut "ra" "xs" [] "c0" "c2" (lit 2), .declare "s" "s" "ra" "s1"]
  [cut "rb" "xs" [] "c5" "c7" (lit 2), .declare "s" "s" "rb" "s2"]).applyAll [.read "vs" "s" []]
/-- `set s^[1] = 9;`. -/
def eitherSet : Runs := either.applyAll [.through "vs" [.index "c1"] (.value "c9") "x1"]

/-- `let s = if m < 10 { &xs[2..5] } else { &ys[2..5] };`. -/
def two : Runs := (ite ((entered [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)]
    [is (len (n "xs")) 9, all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5)),
     is (len (n "ys")) 9, all "a" (len (n "ys")) (le (at_ "ys" "a") (lit 4))]).applyAll consts)
  [cut "ra" "xs" [] "c2" "c5" (lit 3), .declare "s" "s" "ra" "s1"]
  [cut "rb" "ys" [] "c2" "c5" (lit 3), .declare "s" "s" "rb" "s2"]).applyAll [.read "vs" "s" []]

/-! ### Endpoints that are values: `let s = &xs[a..b]; setSecond(q: s);` -/

def between (reqs : List Rel) : Runs :=
  fill (((entered [("xs", .arr u64, false), ("a", u64, false), ("b", u64, false), ("i", u64, false)]
    ([.rel (le (n "a") (n "b")), .rel (le (n "b") (len (n "xs"))), .rel (lt (n "i") (len (n "xs"))),
      all "k" (len (n "xs")) (le (at_ "xs" "k") (lit 5))] ++ reqs.map Stated.rel)).applyAll
    [.read "va" "a" [], .read "vb" "b" []]).applyAll [cut "rs" "xs" [] "va" "vb" (.sub (.name "vb") (.name "va"))]) "rs"
def atI : Stated := .rel (le (at_ "xs" "i") (lit 5))
-- The same of each element a range clause names.

/-! ### A range taken through a reference to the array: `let p = &xs; let s = &p^[2..5];` -/

def through : Runs := xs.applyAll [.form "p" "xs" [] (.ref (.arr u64)) none, slice "rs" "p" "c2" "c5" 3]

/-! ## Elements with fields: `let s = &ws[2..5];`

`ws` has nine elements, each with `lo <= 5` and `hi <= 5`. -/

namespace Fields

def ws : Runs := (entered [("ws", .arr .pair, false)] [is (len (n "ws")) 9, all "a" (len (n "ws")) (le (lo (at_ "ws" "a")) (lit 5)),
  all "a" (len (n "ws")) (le (hi (at_ "ws" "a")) (lit 5))]).applyAll (consts ++ [cut "rs" "ws" [] "c2" "c5" (lit 3) .pair])
def known (f : Term → Term) (st : Runs) : List Nat :=
  if derived st (is (len (n "ws")) 9) then (List.range 9).filter fun (i : Nat) => derived st (.rel (le (f (element "ws" i)) (lit 5)))
  else []
/-- `set s^[1].lo = 9;`. -/
def set : Runs := ws.applyAll [.through "rs" [.index "c1", .field "lo"] (.value "c9") "w1"]
/-- `setSecond(q: s);`. -/
def filled : Runs := call ws "setSecond" "q" "rs" (.arr .pair)
/-- `let e = &s^[1]; bump(p: e);`, which writes the field `lo` of element 3. -/
def part : Runs := call (ws.applyAll [.refPart "re" "rs" [.index "c1"] (.ref .pair)]) "bump" "p" "re" .pair

end Fields

/-! ## A range parameter: `v: &[u64]`

Each element has a value at entry, after a write and after a call. -/

namespace Parameter

def item (x : String) : Term := .index (deref "v") (n x)
def bound : List Rel := [lt (n "i") (len (deref "v"))]
def entry (reqs : List Rel := bound) (ty : T := u64) : Runs :=
  (entered [("v", .ref (.arr ty), true), ("i", u64, false), ("j", u64, false)] (reqs.map Stated.rel) [("v", .contiguous)]).applyAll
    (consts ++ [.read "rv" "v" [], .read "vi" "i" [], .read "vj" "j" []])
def defined (st : Runs) (t : Term) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.defined .localInvariant 0 t)

/-- `set v^[j] = 1;`. -/
def set (reqs : List Rel) : Runs := (entry reqs).applyAll [.through "rv" [.index "vj"] (.value "c1") "v1"]
-- Two calls one after the other, and the length after them.
def twice (reqs : List Rel) : Runs := fill (fill (entry reqs) "rv" "one") "rv" "two"
/-- `let t = &v^[1..3]; setSecond(q: t);`. -/
def sliced (reqs : List Rel) : Runs := fill ((entry (le (lit 3) (len (deref "v")) :: reqs)).applyAll [slice "rt" "rv" "c1" "c3" 2]) "rt"
-- A field of an element, and its range.
-- The subscript is an element itself.

end Parameter

/-! ## A reference a loop binds again -/

namespace Rebound

/-- `let r = &ws[i]; loop { .. set r = &ws[m]; }` at the loop's head, whose
header finds `r` at `at_` and may change `lo` of each element. -/
def looped (at_ : HeaderLoc) (steps : SPath) (ty : T) : Runs := (header runs (fun _ _ => false)
  ((entered [("ws", .arr .pair, false), ("i", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "m") (len (n "ws"))), is (len (n "ws")) 9,
     all "a" (len (n "ws")) (le (hi (DerivedObligations.at_ "ws" "a")) (lit 5))]).applyAll
    (consts ++ [.read "vi" "i" [], .form "re" "ws" (.index "vi" :: steps) (.ref ty) none, .declare "r" "r" "re" "r0"]))
  { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })], summaries := [("r", [at_])], invariants := [] }).applyAll
  [.read "vr" "r" []]
def every : Stated := all "a" (len (n "ws")) (le (hi (at_ "ws" "a")) (lit 5))
def length : Stated := is (len (n "ws")) 9
def element : Runs := looped { root := "ws", steps := [.place (.index "*")] } [] .pair
/-- `bump(p: r);`, twice, and once more through the reference bound again. -/
def bumped (st : Runs) (ref site : String) : Runs := call st "bump" "p" ref .pair site
def again : Runs := bumped ((bumped (bumped element "vr" "one") "vr" "two").applyAll
  [.read "vm" "m" [], .form "rm" "ws" [.index "vm"] (.ref .pair) none]) "rm" "three"
/-- `set r^.lo = 9;`, which writes that field alone. -/
def set : Runs := element.applyAll [.through "vr" [.field "lo"] (.value "c9") "w1"]
/-- `r = &ws[i].lo`, bound again to `&ws[m].lo`, and a call that writes `r^`. -/
def field : Runs := looped { root := "ws", steps := [.place (.index "*"), .place (.field "lo")] } [.field "lo"] u64

end Rebound

end RangeFactsTesting


namespace RangeFactsTesting
open DerivedObligationsTesting (derived lo hi)
open DerivedObligations (le at_)
def timed {α : Type} [ToString α] (name : String) (f : Unit → α) : IO Unit := do
  let t ← IO.monoMsNow
  let r ← IO.lazyPure f
  let s := toString r
  let t' ← (IO.monoMsNow : BaseIO Nat)
  IO.println s!"PROBE {name}: {s} in {t' - t} ms"
def hiAt (x : String) : Stated := .rel (le (hi (at_ "ws" x)) (lit 5))
def ln (st : Runs) (x : String) : Bool := derived st (is (len (n x)) 9)
open Rebound in
def b1 : Runs := bumped element "vr" "one"
open Rebound in
def b2 : Runs := bumped b1 "vr" "two"
def b2' : Runs := b2.applyAll [.read "vm" "m" [], .form "rm" "ws" [.index "vm"] (.ref .pair) none]
open Rebound in
def b3 : Runs := bumped (element.applyAll [.read "vm" "m" [], .form "rm" "ws" [.index "vm"] (.ref .pair) none]) "rm" "three"
open Rebound in
def b4 : Runs := bumped (b1.applyAll [.read "vm" "m" [], .form "rm" "ws" [.index "vm"] (.ref .pair) none]) "rm" "three"
#eval timed "whole" fun _ => (known (whole "c2" "c2" 0), known (whole "c0" "c9" 9), known (whole "c8" "c9" 1), known (whole "c0" "c1" 1))
#eval timed "pair" fun _ => known (fill (fill pair "ra" "one") "rb" "two")
#eval timed "pair set" fun _ => known (fill ((fill pair "ra" "one").applyAll [.write "xs" [.index "c3"] (.value "c9") "x3"]) "rb" "two")
#eval timed "nested rw" fun _ => known (fill nested "rw")
#eval timed "nested rt" fun _ => known (fill nested "rt")
#eval timed "put rw" fun _ => known (put "rw" "c0")
#eval timed "put rt" fun _ => known (put "rt" "c3")
#eval timed "either" fun _ => known (fill either "vs")
#eval timed "eitherSet" fun _ => known eitherSet
#eval timed "eitherSet 9" fun _ => known eitherSet "xs" 9
#eval timed "two len" fun _ => (ln (fill two "vs") "xs", ln (fill two "vs") "ys", ln two "xs")
#eval timed "two el" fun _ => (derived (fill two "vs") (.rel (le (element "xs" 1) (lit 5))), derived two (.rel (le (element "xs" 1) (lit 5))))
#eval timed "between" fun _ => (derived (between []) atI, derived (between [le (n "b") (n "i")]) atI)
#eval timed "between all" fun _ => derived (between []) (all "k" (n "b") (le (at_ "xs" "k") (lit 5)))
#eval timed "through" fun _ => (through.WellFormed, (fill through "rs").WellFormed, ln (fill through "rs") "xs", derived (fill through "rs") (.rel (le (element "xs" 1) (lit 5))))
#eval timed "fields set lo" fun _ => Fields.known lo Fields.set
#eval timed "fields set hi" fun _ => Fields.known hi Fields.set
#eval timed "fields filled" fun _ => (Fields.known lo Fields.filled, Fields.known hi Fields.filled)
#eval timed "fields part" fun _ => (Fields.part.WellFormed, ln Fields.part "ws", derived Fields.part (.rel (le (hi (element "ws" 1)) (lit 5))))
#eval timed "param" fun _ => (Parameter.defined (Parameter.twice Parameter.bound) (Parameter.item "i"), Parameter.defined (Parameter.sliced []) (Parameter.item "i"))
#eval timed "b1" fun _ => (b1.WellFormed, ln b1 "ws", derived b1 (hiAt "i"), derived b1 Rebound.every)
#eval timed "b2" fun _ => (b2.WellFormed, ln b2 "ws", derived b2 (hiAt "i"), derived b2 Rebound.every)
#eval timed "b3" fun _ => (b3.WellFormed, ln b3 "ws", derived b3 (hiAt "i"), derived b3 Rebound.every)
#eval timed "b4" fun _ => (b4.WellFormed, ln b4 "ws", derived b4 (hiAt "i"), derived b4 Rebound.every)
#eval timed "again" fun _ => (Rebound.again.WellFormed, ln Rebound.again "ws", derived Rebound.again (hiAt "i"))
#eval timed "again every" fun _ => derived Rebound.again Rebound.every
#eval timed "rebound set" fun _ => (derived Rebound.set Rebound.length, derived Rebound.set Rebound.every)
end RangeFactsTesting
