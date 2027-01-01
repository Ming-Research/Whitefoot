import Fixtures.HeaderFactsTesting
import Whitefoot.TypeCells

/-!
# More steps through a range, a rebound reference and an element of one (#2074)

`KeptFactsTesting.lean` takes one range of an array, one call and one element
type. Here two ranges meet at a join, endpoints are values, a range is taken of
another or through a reference to the array, the elements have fields, and a step
is made twice. REF-4 says which elements a range has, STATE-3 that a step keeps
every place it does not write and that a write through a reference of several
targets changes the one selected, STATE-5 what a header keeps, and OWN-1 and
WIN-3 that no element of a range is without a value.
-/

namespace RangeFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all derived)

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
  scalar _ v := v.isInt 64 false
  releaseAction _ := false
  word := u64
  size _ := none
  noValue _ := false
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

#guard known xs == but []

/-- `&xs[2..2]` has no element, `&xs[0..9]` each. -/
def whole (lo hi : String) (count : Int) : Runs := fill (xs.applyAll [cut "rs" "xs" [] lo hi (lit count)]) "rs"
#guard known (whole "c2" "c2" 0) == but []
#guard known (whole "c0" "c9" 9) == []
#guard derived (whole "c0" "c9" 9) (is (len (n "xs")) 9)
#guard known (whole "c8" "c9" 1) == but [8]
#guard known (whole "c0" "c1" 1) == but [0]

/-- Two ranges, one call through each, and an element set between. -/
def pair : Runs := xs.applyAll [cut "ra" "xs" [] "c0" "c2" (lit 2), cut "rb" "xs" [] "c5" "c7" (lit 2)]
#guard known (fill (fill pair "ra" "one") "rb" "two") == but [0, 1, 5, 6]
#guard known (fill ((fill pair "ra" "one").applyAll [.write "xs" [.index "c3"] (.value "c9") "x3"]) "rb" "two") == but [0, 1, 3, 5, 6]
#guard derived (fill ((fill pair "ra" "one").applyAll [.write "xs" [.index "c3"] (.value "c9") "x3"]) "rb" "two") (is (element "xs" 3) 9)

/-- `let s = &xs[1..7]; let t = &s[1..5]; let w = &t[2..3];`, element 4. -/
def nested : Runs := xs.applyAll [cut "rs" "xs" [] "c1" "c7" (lit 6), slice "rt" "rs" "c1" "c5" 4, slice "rw" "rt" "c2" "c3" 1]
#guard known (fill nested "rw") == but [4]
#guard known (fill nested "rt") == but [2, 3, 4, 5]
/-- `set w^[0] = 9;` and `set t^[3] = 9;`. -/
def put (ref at_ : String) : Runs := nested.applyAll [.through ref [.index at_] (.value "c9") "x1"]
#guard known (put "rw" "c0") == but [4] && known (put "rt" "c3") == but [5]
#guard known (put "rw" "c0") "xs" 9 == but []

/-! ### Two ranges at a join -/

/-- `let s = if m < 10 { &xs[0..2] } else { &xs[5..7] };`. -/
def either : Runs := (ite xs
  [cut "ra" "xs" [] "c0" "c2" (lit 2), .declare "s" "s" "ra" "s1"]
  [cut "rb" "xs" [] "c5" "c7" (lit 2), .declare "s" "s" "rb" "s2"]).applyAll [.read "vs" "s" []]
#guard known (fill either "vs") == but [0, 1, 5, 6]
/-- `set s^[1] = 9;`. -/
def eitherSet : Runs := either.applyAll [.through "vs" [.index "c1"] (.value "c9") "x1"]
#guard known eitherSet == but [1, 6]
#guard known eitherSet "xs" 9 == but []

/-- `let s = if m < 10 { &xs[2..5] } else { &ys[2..5] };`. -/
def two : Runs := (ite ((entered [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)]
    [is (len (n "xs")) 9, all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5)),
     is (len (n "ys")) 9, all "a" (len (n "ys")) (le (at_ "ys" "a") (lit 4))]).applyAll consts)
  [cut "ra" "xs" [] "c2" "c5" (lit 3), .declare "s" "s" "ra" "s1"]
  [cut "rb" "ys" [] "c2" "c5" (lit 3), .declare "s" "s" "rb" "s2"]).applyAll [.read "vs" "s" []]
-- The two arrays are two roots, and each keeps what lies outside its own range.
#guard [is (len (n "xs")) 9, .rel (le (element "xs" 1) (lit 5)), is (len (n "ys")) 9, .rel (le (element "ys" 1) (lit 4))].all
  fun g => derived two g && derived (fill two "vs") g
#guard !derived (fill two "vs") (.rel (le (element "xs" 3) (lit 5)))
#guard !derived (fill two "vs") (.rel (le (element "ys" 3) (lit 4)))
/-- `set s^[1] = 9;`. -/
def twoSet : Runs := two.applyAll [.through "vs" [.index "c1"] (.value "c9") "x1"]
#guard known twoSet == but [3] && known twoSet "ys" 4 == but [3]

/-! ### Endpoints that are values: `let s = &xs[a..b]; setSecond(q: s);` -/

def between (reqs : List Rel) : Runs :=
  fill (((entered [("xs", .arr u64, false), ("a", u64, false), ("b", u64, false), ("i", u64, false)]
    ([.rel (le (n "a") (n "b")), .rel (le (n "b") (len (n "xs"))), .rel (lt (n "i") (len (n "xs"))),
      all "k" (len (n "xs")) (le (at_ "xs" "k") (lit 5))] ++ reqs.map Stated.rel)).applyAll
    [.read "va" "a" [], .read "vb" "b" []]).applyAll [cut "rs" "xs" [] "va" "vb" (.sub (.name "vb") (.name "va"))]) "rs"
def atI : Stated := .rel (le (at_ "xs" "i") (lit 5))
#guard derived (between [lt (n "i") (n "a")]) atI
#guard derived (between [le (n "b") (n "i")]) atI
#guard derived (between [eq (n "a") (n "b")]) atI
#guard !derived (between []) atI
#guard !derived (between [le (n "i") (n "a")]) atI
#guard !derived (between [lt (n "i") (n "b")]) atI
-- The same of each element a range clause names.
#guard derived (between []) (all "k" (n "a") (le (at_ "xs" "k") (lit 5)))
#guard derived (between []) (all "k" (len (n "xs")) (le (at_ "xs" "k") (lit 5)) [le (n "b") (n "k")])
#guard !derived (between []) (all "k" (n "b") (le (at_ "xs" "k") (lit 5)))

/-! ### A range taken through a reference to the array: `let p = &xs; let s = &p^[2..5];` -/

def through : Runs := xs.applyAll [.form "p" "xs" [] (.ref (.arr u64)) none, slice "rs" "p" "c2" "c5" 3]
#guard known (fill through "rs") == but [2, 3, 4]
/-- `let p = &rows[i]; let s = &p^[2..5];`, where `rows[j]` is another row. -/
def throughRow : Runs := fill ((entered [("rows", .arr (.arr u64), false), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (n "rows"))), .rel (lt (n "j") (len (n "rows"))), .rel (.cmp .ne (n "i") (n "j")),
     is (len (at_ "rows" "i")) 9, is (len (at_ "rows" "j")) 9, is (.index (at_ "rows" "i") (lit 1)) 5,
     is (.index (at_ "rows" "i") (lit 3)) 5,
     is (.index (at_ "rows" "j") (lit 3)) 5]).applyAll
  (consts ++ [.read "vi" "i" [], .form "p" "rows" [.index "vi"] (.ref (.arr u64)) none, slice "rs" "p" "c2" "c5" 3])) "rs"
#guard derived throughRow (is (.index (at_ "rows" "i") (lit 1)) 5)
#guard derived throughRow (is (.index (at_ "rows" "j") (lit 3)) 5)
#guard !derived throughRow (is (.index (at_ "rows" "i") (lit 3)) 5)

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
#guard known lo set == but [3] && known hi set == but []
/-- `setSecond(q: s);`. -/
def filled : Runs := call ws "setSecond" "q" "rs" (.arr .pair)
#guard known lo filled == but [2, 3, 4] && known hi filled == but [2, 3, 4]
/-- `let e = &s^[1]; bump(p: e);`, which writes the field `lo` of element 3. -/
def part : Runs := call (ws.applyAll [.refPart "re" "rs" [.index "c1"] (.ref .pair)]) "bump" "p" "re" .pair
#guard known lo part == but [3] && known hi part == but []
/-- `let e = &s^[1]; set e^.lo = 9;`, and a call that writes each field of `e^`. -/
def partSet : Runs := ws.applyAll [.refPart "re" "rs" [.index "c1"] (.ref .pair), .through "re" [.field "lo"] (.value "c9") "w1"]
#guard known lo partSet == but [3] && known hi partSet == but []
def partFilled : Runs := call (ws.applyAll [.refPart "re" "rs" [.index "c1"] (.ref .pair)]) "setSecond" "q" "re" .pair
#guard known lo partFilled == but [3] && known hi partFilled == but [3]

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

#guard defined (entry) (item "i") && !defined (entry []) (item "i")
/-- `set v^[j] = 1;`. -/
def set (reqs : List Rel) : Runs := (entry reqs).applyAll [.through "rv" [.index "vj"] (.value "c1") "v1"]
#guard defined (set (lt (n "j") (len (deref "v")) :: bound)) (item "i")
#guard !defined (set [lt (n "j") (len (deref "v"))]) (item "i")
#guard !derived (set (le (item "i") (lit 5) :: lt (n "j") (len (deref "v")) :: bound)) (.rel (le (item "i") (lit 0)))
-- Two calls one after the other, and the length after them.
def twice (reqs : List Rel) : Runs := fill (fill (entry reqs) "rv" "one") "rv" "two"
#guard defined (twice bound) (item "i") && !defined (twice []) (item "i")
#guard derived (twice bound) (.rel (lt (n "i") (len (deref "v"))))
/-- `let t = &v^[1..3]; setSecond(q: t);`. -/
def sliced (reqs : List Rel) : Runs := fill ((entry (le (lit 3) (len (deref "v")) :: reqs)).applyAll [slice "rt" "rv" "c1" "c3" 2]) "rt"
#guard defined (sliced bound) (item "i") && !defined (sliced []) (item "i")
-- A field of an element, and its range.
#guard defined (entry bound .pair) (lo (item "i")) && !defined (entry [] .pair) (lo (item "i"))
#guard derived (entry bound .pair) (.rel (ge (hi (item "i")) (lit 0)))
#guard !derived (entry bound .pair) (.rel (ge (hi (item "i")) (lit 1)))
-- The subscript is an element itself. That it is inside is a requirement on an
-- element, and a later read of it at the same version is the same value [STATE-3].
#guard (entry (lt (item "i") (len (deref "v")) :: bound)).WellFormed &&
  defined (entry (lt (item "i") (len (deref "v")) :: bound)) (.index (deref "v") (item "i"))
#guard !defined (entry) (.index (deref "v") (item "i"))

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
#guard derived element every && derived element length
/-- `bump(p: r);`, twice, and once more through the reference bound again. -/
def bumped (st : Runs) (ref site : String) : Runs := call st "bump" "p" ref .pair site
def twice : Runs := bumped (bumped element "vr" "one") "vr" "two"
#guard derived twice every && derived twice length
#guard derived twice (.rel (le (hi (at_ "ws" "i")) (lit 5)))
#guard !derived twice (.rel (le (hi (at_ "ws" "i")) (lit 4)))
def again : Runs := bumped (twice.applyAll
  [.read "vm" "m" [], .form "rm" "ws" [.index "vm"] (.ref .pair) none]) "rm" "three"
#guard derived again every
#guard derived again (.rel (le (hi (at_ "ws" "i")) (lit 5))) && derived again length
#guard !derived again (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#guard !derived (call element "setSecond" "q" "vr" .pair) every
#guard derived (call element "setSecond" "q" "vr" .pair) length
/-- `set r^.lo = 9;`, which writes that field alone. -/
def set : Runs := element.applyAll [.through "vr" [.field "lo"] (.value "c9") "w1"]
#guard derived set length
#guard derived set every
/-- `r = &ws[i].lo`, bound again to `&ws[m].lo`, and a call that writes `r^`. -/
def field : Runs := looped { root := "ws", steps := [.place (.index "*"), .place (.field "lo")] } [.field "lo"] u64
#guard derived (call field "setSecond" "q" "vr" u64) every
#guard derived (call field "setSecond" "q" "vr" u64) length

end Rebound

namespace Paired

abbrev pages : StateSetting :=
  { stSetting with
    rangeCells := some { cells with
      pageSize := fun _ => 4
      segmented := fun _ => true
      segmentExtent := fun _ _ => L3.extent [4, 4, 1] } }

/-- `let s = &xs.page(0); let t = &xs.page(1); set s^[0] = 3;` and, where
`again`, `set t^[0] = 9;`, for the runs `first` and `second` of `xs`. Two pages,
and two segments, have no element in common [OWN-7, REF-4]. -/
def paired (first second : Capture × Int) (again : Bool) (offset := "zero") (initial := "zero") :
    State pages :=
  ((stateAtEntry pages
    { fn := "f", params := [("xs", .arr u64, false)], ctx := {},
      contract := { params := ["xs"], result := "result", requires := [.rel (eq (len (n "xs")) (lit 9))], ensures := [] } }).applyAll
    [.lit "zero" (u 0) u64, .lit "one" (u 1) u64, .lit "two" (u 2) u64,
     .lit "three" (u 3) u64, .lit "nine" (u 9) u64,
     .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) first.1 (lit first.2), .declare "s" "s" "rs" "s0",
     .formRange "rt" "tn" "xs" [] (.ref (.arr u64)) second.1 (lit second.2), .declare "t" "t" "rt" "t0",
     .through "rs" [.index initial] (.value "three") "xs1"]).applyAll
    (if again then [.through "rt" [.index offset] (.value "nine") "xs2"] else [])
def readBack : Stated := .rel (eq (.index (deref "s") (lit 0)) (lit 3))
def stays (first second : Capture × Int) : Bool :=
  derived (paired first second false) readBack && derived (paired first second true) readBack
def turns (first second : Capture × Int) : Bool :=
  derived (paired first second false) readBack && (paired first second true).WellFormed &&
    !derived (paired first second true) readBack

-- Separate the first write's read-back from preservation by the second.
#guard (paired (.page "zero", 4) (.page "one", 4) false).WellFormed
#guard derived (paired (.page "zero", 4) (.page "one", 4) false) (.rel (eq (len (deref "s")) (lit 4)))
#guard derived (paired (.page "zero", 4) (.page "one", 4) false)
  (.rel (ge (.index (deref "s") (lit 0)) (lit 0)))
#guard derived (paired (.page "zero", 4) (.page "one", 4) false) readBack
#guard derived (paired (.segment "zero", 4) (.segment "one", 4) false) readBack
#guard derived (paired (.all, 9) (.all, 9) false) readBack
-- The stored element is selected by its relative offset within the run.
def secondSlot := paired (.interval .contiguous "one" "three" none, 2)
  (.interval .contiguous "zero" "one" none, 1) false (initial := "one")
#guard secondSlot.WellFormed
#guard derived secondSlot (.rel (eq (.index (deref "s") (lit 1)) (lit 3)))
#guard !derived secondSlot readBack
#guard stays (.page "zero", 4) (.page "one", 4)
-- The third page of nine elements has just one element.
#guard stays (.page "two", 1) (.page "zero", 4)
#guard stays (.segment "zero", 4) (.segment "one", 4)
#guard stays (.segment "two", 1) (.segment "zero", 4)
#guard turns (.segment "one", 4) (.segment "one", 4)
#guard stays (.interval .contiguous "zero" "one" none, 1) (.interval .contiguous "one" "three" none, 2)
-- Reverse the shared endpoint and cross two writes. A second capture
-- of the same interval, on the other hand, can overwrite the element.
def earlier := paired (.interval .contiguous "one" "three" none, 2)
  (.interval .contiguous "zero" "one" none, 1) true
#guard derived earlier readBack
#guard derived (earlier.applyAll [.through "rt" [.index "zero"] (.value "one") "xs3"]) readBack
#guard turns (.interval .contiguous "one" "three" none, 2) (.interval .contiguous "one" "three" none, 2)
#guard turns (.page "zero", 4) (.page "zero", 4)
#guard turns (.all, 9) (.all, 9)
#guard derived (paired (.all, 9) (.all, 9) true "one") readBack
#guard derived (paired (.all, 9) (.all, 9) true "zero" "one")
  (.rel (eq (.index (deref "s") (lit 1)) (lit 3)))
-- A later write elsewhere cannot restore an overwritten value.
def changedAll := (paired (.all, 9) (.all, 9) true "one").applyAll
  [.through "rt" [.index "zero"] (.value "nine") "xs3",
   .through "rt" [.index "two"] (.value "one") "xs4"]
#guard changedAll.WellFormed && !derived changedAll readBack
#guard turns (.all, 9) (.segment "one", 4)
#guard turns (.page "zero", 4) (.interval .contiguous "one" "three" none, 2)

end Paired

end RangeFactsTesting
