import Fixtures.KeptFactsTesting

/-!
# What writes and calls leave known, in combination (#2071)

`KeptFactsTesting.lean` takes each form by itself. Here a reference of several
targets leads to elements, its arms change the container before they form it,
calls nest and repeat, and range clauses read through a reference parameter in
the forms a program writes. What each obligation should be is read from the
specification alone: STATE-3 gives each target's root its new version
under the condition that selects the target, and keeps every place disjoint
from the changed one; STATE-5 does so at a header; REL-4 says where a read is
defined; DER-1 derives. Beside each obligation that follows is a near one that
is false at some arrival.
-/

namespace KeptFactsCornersTesting

open Kernel RelProbe StateProbe
open DerivedObligationsTesting (formedRefusal)
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived)
open KeptFactsTesting (defined call)

def is (t : Term) (z : Int) : Stated := .rel (eq t (lit z))
/-- Whether each element, field and payload a clause's conclusions read is defined at each tuple of its
binders, which is an obligation of its own [REL-4]. -/
def readsDefined {σ : StateSetting} (st : State σ) : Stated → Bool
  | .rel _ => false
  | .range c => st.WellFormed && (c.concl.flatMap Rel.reads).all fun t => match t with
    | .index .. | .field .. | .payload .. => ObligationProblem.derives st (.scopedDefined .localInvariant 0 c.binders t)
    | _ => true
def again (info : CallInfo stSetting) : CallInfo stSetting := { info with result := "got2", site := "call2" }

/-! ## A reference to one of two elements

`i`, `j`, `k` and `d` are different subscripts of `ws`, every `lo` is 6, and
`hi` is 7 at `i` and 8 elsewhere. -/

namespace Elements

def names : List String := ["i", "j", "k", "d"]
def known : List Stated :=
  names.map (fun x => .rel (lt (n x) (len (n "ws")))) ++
  [("i", "j"), ("i", "k"), ("i", "d"), ("j", "k"), ("j", "d"), ("k", "d")].map (fun e => .rel (.cmp .ne (n e.1) (n e.2))) ++
  names.map (fun x => is (lo (at_ "ws" x)) 6) ++
  names.map (fun x => is (hi (at_ "ws" x)) (if x == "i" then 7 else 8)) ++ [is (len (n "ws")) 9]
def fork : St := (stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++ names.map (fun x => (x, u64, false))) known)).applyAll
  (small ++ names.map (fun x => (.read s!"v{x}" x [] : Act stSetting)) ++ [.lit "one" (u 1) u64, .lit "two" (u 2) u64])
def to (x : String) : List (Act stSetting) :=
  [.form s!"r{x}" "ws" [.index s!"v{x}"] (.ref .pair) none, .declare "r" "r" s!"r{x}" s!"r at {x}"]
/-- `if m < 10 { yes; r = &ws[i]; } else { no; r = &ws[j]; }`. -/
def choice (yes no : List (Act stSetting)) : St := (ite fork (yes ++ to "i") (no ++ to "j")).applyAll [.read "vr" "r" []]
def bump (st : St) : St := callContinuation stSetting st (call "bump" "p" "vr" .pair)

def st : St := choice [] []
#guard derived st (is (lo (deref "r")) 6)
#guard derived st (.rel (le (hi (deref "r")) (lit 8)))
#guard !derived st (.rel (le (hi (deref "r")) (lit 7)))
def hiI : Stated := is (hi (at_ "ws" "i")) 7
def hiJ : Stated := is (hi (at_ "ws" "j")) 8
def loK : Stated := is (lo (at_ "ws" "k")) 6
def length : Stated := is (len (n "ws")) 9
def loI : Stated := is (lo (at_ "ws" "i")) 6
def loJ : Stated := is (lo (at_ "ws" "j")) 6
def kept : List Stated := [hiI, hiJ, loK, length]
def lost : List Stated := [loI, loJ]
#guard derived (bump st) hiI
#guard derived (bump st) hiJ
#guard derived (bump st) loK
#guard derived (bump st) length
#guard !derived (bump st) loI
#guard !derived (bump st) loJ
#guard !derived (bump st) (is (lo (deref "r")) 6)
#guard derived (bump st) (.rel (le (hi (deref "r")) (lit 8)))
#guard !derived (bump st) (.rel (le (hi (deref "r")) (lit 7)))
/-- The same call again. -/
def twice : St := callContinuation stSetting (bump st) (again (call "bump" "p" "vr" .pair))
#guard kept.all (derived twice)
#guard lost.all (!derived twice ·)

/-- On the edge where `m >= 10` the call changed `ws[j]` alone. -/
def edge (on : Bool) : St := (bump st).applyAll [.branch "small" on "later"]
#guard derived (edge false) loI
#guard !derived (edge false) loJ
#guard derived (edge true) loJ
#guard !derived (edge true) loI

/-- `set r^.lo = 1;`. -/
def written : St := st.applyAll [.through "vr" [.field "lo"] (.value "one") "wsw"]
#guard derived written hiI
#guard derived written hiJ
#guard derived written loK
#guard derived written length
#guard !derived written loI
#guard derived written (.rel (le (lo (at_ "ws" "i")) (lit 6)))
#guard !derived written (is (lo (deref "r")) 6)
#guard derived written (is (lo (deref "r")) 1)
#guard !derived written (.rel (le (lo (deref "r")) (lit 0)))
-- and a call after it.
#guard derived (bump written) loK
#guard derived (bump written) hiI

/-! Each arm changes `ws` before it forms its reference, so the two targets are
formed in two versions. -/

def set_ (x v ver : String) : Act stSetting := .write "ws" [.index x, .field "hi"] (.value v) ver
/-- `if m < 10 { set ws[d].hi = 1; r = &ws[i]; } else { r = &ws[j]; }`. -/
def oneArm : St := choice [set_ "vd" "one" "ws1"] []
#guard kept.all (derived oneArm)
/-- `let c = r^.lo;`. -/
def copied : St := oneArm.applyAll [.readThrough "vc" "vr" [.field "lo"], .declare "c" "c" "vc" "c0"]
#guard derived copied (is (n "c") 6)
#guard !derived copied (.rel (le (n "c") (lit 5)))
#guard derived (bump oneArm) hiI
#guard derived (bump oneArm) hiJ
#guard derived (bump oneArm) loK
#guard derived (bump oneArm) length
#guard !derived (bump oneArm) loI
#guard !derived (bump oneArm) loJ
/-- `if m < 10 { set ws[d].hi = 1; r = &ws[i]; } else { set ws[d].hi = 2; r = &ws[j]; }`. -/
def bothArms : St := choice [set_ "vd" "one" "ws1"] [set_ "vd" "two" "ws2"]
#guard kept.all (derived bothArms)
#guard derived (bump bothArms) hiI
#guard derived (bump bothArms) loK
#guard derived (bump bothArms) length
#guard !derived (bump bothArms) loI

/-- `if m < 10 { bump(p: &ws[i]); }`, then `bump(p: &ws[j]);`, both formed before. -/
def inArm : St :=
  let fork := fork.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none, .form "rj" "ws" [.index "vj"] (.ref .pair) none]
  let st := join stSetting "J" fork
    [callContinuation stSetting (fork.applyAll [.branch "small" true "then"]) (call "bump" "p" "ri" .pair),
     fork.applyAll [.branch "small" false "else"]]
  callContinuation stSetting st (again (call "bump" "p" "rj" .pair))
#guard [hiI, loK].all (derived inArm)
#guard !derived inArm loJ

/-- A loop that calls `bump(p: r)`, `r` chosen before it: a call in its body. -/
def loop : St := bump (header stSetting (fun _ _ => false) st { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })] })
#guard derived loop hiI
#guard derived loop hiJ
#guard derived loop length
#guard !derived loop loK
#guard lost.all (!derived loop ·)

/-! ### Range facts over what a call leaves -/

def every (f : Term → Term) (z : Int) (guards : List Rel := []) : Stated :=
  all "a" (len (n "ws")) (le (f (at_ "ws" "a")) (lit z)) guards
def ranged : St := (stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))), every lo 5, every hi 5])).applyAll
  (small ++ [.read "vi" "i" [], .read "vj" "j" []])
def one : St := callContinuation stSetting (ranged.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none]) (call "bump" "p" "ri" .pair)
def other (x : String) : Rel := .cmp .ne (n "a") (n x)
#guard derived one (every hi 5)
#guard !derived one (every hi 4)
-- The type of `ws[i]` gives `lo <= hi` there after the call, so 5 bounds each `lo` still.
#guard derived one (every lo 5)
#guard !derived one (every lo 4)
#guard derived one (every lo 5 [other "i"])
#guard !derived one (every lo 4 [other "i"])
def either : St := bump ((ite ranged (to "i") (to "j")).applyAll [.read "vr" "r" []])
#guard derived either (every hi 5)
#guard !derived either (every hi 4)
#guard !derived either (every lo 5)
#guard derived either (every lo 5 [other "i", other "j"])
#guard !derived either (every lo 5 [other "i"])

/-! ### An operation table row through the reference -/

open DerivedObligationsTesting.CallForms (ticks) in
/-- `tick(p: &ws[i].lo);`. -/
def ticked : State ticks :=
  callContinuation ticks ((stateAtEntry ticks
      { fn := "f", params := [("ws", T.arr .pair, false)] ++ names.map (fun x => (x, u64, false)), ctx := {}
        contract := { params := "ws" :: names, result := "result", requires := known, ensures := [] } }).applyAll
    [.read "vi" "i" [], .form "ri" "ws" [.index "vi", .field "lo"] (.ref u64) none])
    { callee := "tick", values := [], refs := [("p", "ri")], ctx := { params := [("p", T.ref u64)], written := ["p"] },
      contract := { params := ["p"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
#guard derived ticked hiI
#guard derived ticked loK
#guard derived ticked length
#guard derived ticked loJ
#guard !derived ticked loI

/-! ### Two references in one call -/

/-- `both` writes `p^.lo` and `q^.lo`. -/
def pairs : StateSetting :=
  { stSetting with rowWrites := fun f => if f == "both" then [("p", { path := [.field "lo"] }), ("q", { path := [.field "lo"] })] else [] }
/-- `both(p: &ws[i], q: &ws[j]);`. -/
def two : State pairs :=
  callContinuation pairs ((stateAtEntry pairs
      { fn := "f", params := [("ws", T.arr .pair, false)] ++ names.map (fun x => (x, u64, false)), ctx := {}
        contract := { params := "ws" :: names, result := "result", requires := known, ensures := [] } }).applyAll
    [.read "vi" "i" [], .read "vj" "j" [], .form "ri" "ws" [.index "vi"] (T.ref .pair) none, .form "rj" "ws" [.index "vj"] (T.ref .pair) none])
    { callee := "both", values := [], refs := [("p", "ri"), ("q", "rj")],
      ctx := { params := [("p", T.ref .pair), ("q", T.ref .pair)], written := ["p", "q"] },
      contract := { params := ["p", "q"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
#guard derived two hiI
#guard derived two hiJ
#guard derived two loK
#guard derived two length
#guard !derived two loI
#guard !derived two loJ

end Elements

/-! ## Reads through a reference to one of two roots, after a step

`w` is `{6, 7, _}` and `z` is `{6, 8, _}`. `let r = if m < 10 { &w } else { &z };`,
each arm with a step before it. Where the first arm ran, `r^` is `w`, and `w` is what
that arm and the later steps left [STATE-3], so each case of the choice contradicts the
negation of each obligation that follows [DER-1]. -/

namespace Chosen

def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("w", .pair, false), ("z", .pair, false)]
    [is (lo (n "w")) 6, is (lo (n "z")) 6, is (hi (n "w")) 7, is (hi (n "z")) 8])).applyAll
  (small ++ [.lit "one" (u 1) u64, .lit "two" (u 2) u64])
def to (x : String) : List (Act stSetting) := [.form s!"r{x}" x [] (.ref .pair) none, .declare "r" "r" s!"r{x}" s!"r at {x}"]
def pick (yes no : List (Act stSetting)) : St := (ite fork (yes ++ to "w") (no ++ to "z")).applyAll [.read "vr" "r" []]
def set_ (x f v ver : String) : Act stSetting := .write x [.field f] (.value v) ver
def atMost (t : Term) (z : Int) : Stated := .rel (le t (lit z))
/-- `let c = r^.f;`. -/
def copy (st : St) (f : String) : St := st.applyAll [.readThrough "vc" "vr" [.field f], .declare "c" "c" "vc" "c0"]
/-- `r^.lo` and `r^.hi` are at most `l` and `h`, read in the relation and by `let c`. -/
def reads (st : St) (l h : Int) : Bool := derived st (atMost (lo (deref "r")) l) && derived st (atMost (hi (deref "r")) h)
def copies (st : St) (l h : Int) : Bool :=
  derived (copy st "lo") (atMost (n "c") l) && derived (copy st "hi") (atMost (n "c") h)
/-- Neither bound can be lower. -/
def tight (st : St) (l h : Int) : Bool :=
  !derived st (atMost (lo (deref "r")) (l - 1)) && !derived st (atMost (hi (deref "r")) (h - 1)) &&
    !derived (copy st "lo") (atMost (n "c") (l - 1)) && !derived (copy st "hi") (atMost (n "c") (h - 1))

def plain : St := pick [] []
#guard reads plain 6 8 && copies plain 6 8 && tight plain 6 8
/-- `set w.lo = 1;` after the choice, and `set w.hi = 1;` in the first arm. -/
def direct : St := plain.applyAll [set_ "w" "lo" "one" "w1"]
#guard reads direct 6 8 && copies direct 6 8 && tight direct 6 8
def oneArm : St := pick [set_ "w" "hi" "one" "w1"] []
#guard reads oneArm 6 8 && copies oneArm 6 8 && tight oneArm 6 8

/-- `set r^.secret = 1;`. -/
def beside : St := plain.applyAll [.through "vr" [.field "secret"] (.value "one") "g1"]
#guard reads beside 6 8
#guard copies beside 6 8
#guard tight beside 6 8
/-- `set r^.lo = 1;`. -/
def written : St := plain.applyAll [.through "vr" [.field "lo"] (.value "one") "g1"]
#guard reads written 1 8
#guard derived (copy written "hi") (atMost (n "c") 8)
#guard derived (copy written "lo") (atMost (n "c") 1)
#guard tight written 1 8
/-- `bump(p: r);`. -/
def called : St := callContinuation stSetting plain (call "bump" "p" "vr" .pair)
#guard derived called (atMost (hi (deref "r")) 8)
#guard derived (copy called "hi") (atMost (n "c") 8)
#guard !derived called (atMost (hi (deref "r")) 7)
#guard !derived called (atMost (lo (deref "r")) 6)

/-- Each arm writes the root it chooses, or the other one. -/
def ownRoots : St := pick [set_ "w" "hi" "one" "w1"] [set_ "z" "hi" "two" "z1"]
#guard reads ownRoots 6 2
#guard copies ownRoots 6 2
#guard tight ownRoots 6 2
def otherRoots : St := pick [set_ "z" "hi" "one" "z1"] [set_ "w" "hi" "two" "w1"]
#guard reads otherRoots 6 8
#guard copies otherRoots 6 8
#guard tight otherRoots 6 8

/-- `set r^.lo = 1; if m < 10 { .. }`: in the arm `r` leads to `w`. -/
def edge : St := written.applyAll [.branch "small" true "later"]
#guard derived edge (is (lo (n "z")) 6)
#guard derived edge (is (lo (n "w")) 1)
#guard derived edge (atMost (hi (deref "r")) 7)
#guard !derived edge (atMost (hi (deref "r")) 6)

/-- `bump(p: r);` where the arm that forms a target wrote a sibling field of it. -/
def armCall (x : String) : St := callContinuation stSetting (pick [set_ x "secret" "one" "g1"] []) (call "bump" "p" "vr" .pair)
#guard derived (armCall "w") (is (hi (n "w")) 7)
#guard derived (armCall "z") (is (hi (n "z")) 8)
#guard derived (armCall "w") (is (hi (n "z")) 8) && derived (armCall "z") (is (hi (n "w")) 7)
#guard !derived (armCall "w") (is (lo (n "w")) 6) && !derived (armCall "z") (is (lo (n "z")) 6)

end Chosen

/-! ## Three targets of two joins

`let r = if m < 10 { if k < 10 { &a } else { &b } } else { &e };`. -/

namespace Nested

def make (x v : String) : List (Act stSetting) :=
  [.construct s!"c{x}" 0 [(.field "lo", "six"), (.field "hi", v), (.field "secret", "zero")] .pair, .declare x x s!"c{x}" s!"{x}0"]
def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("k", u64, false)])).applyAll
  (small ++ [.read "vk" "k" [], .row "inner" "<" ["vk", "ten"] T.bool, .lit "six" (u 6) u64, .lit "seven" (u 7) u64,
    .lit "eight" (u 8) u64, .lit "nine" (u 9) u64, .lit "zero" (u 0) u64] ++ make "a" "seven" ++ make "b" "eight" ++ make "e" "nine")
def to (x : String) : List (Act stSetting) := [.form s!"r{x}" x [] (.ref .pair) none, .declare "r" "r" s!"r{x}" s!"r at {x}"]
def st : St :=
  let yes := fork.applyAll [.branch "small" true "then"]
  let both := join stSetting "K" yes
    [yes.applyAll (.branch "inner" true "then2" :: to "a"), yes.applyAll (.branch "inner" false "else2" :: to "b")]
  (join stSetting "J" fork [both, fork.applyAll (.branch "small" false "else" :: to "e")]).applyAll [.read "vr" "r" []]
#guard derived st (is (lo (deref "r")) 6)
#guard derived st (.rel (le (hi (deref "r")) (lit 9)))
#guard !derived st (.rel (le (hi (deref "r")) (lit 8)))
def called : St := callContinuation stSetting st (call "bump" "p" "vr" .pair)
#guard [("a", 7), ("b", 8), ("e", 9)].all fun x => derived called (is (hi (n x.1)) x.2)
#guard ["a", "b", "e"].all fun x => !derived called (is (lo (n x)) 6)

end Nested

/-! ## An element of an element

`r = &rows[a][b]`, `a != d`, `b != c`. -/

namespace Rows

def cell (x y : String) : Term := .index (at_ "rows" x) (n y)
def params : List (String × T × Bool) := [("rows", .arr (.arr u64), false), ("w", .arr u64, false), ("a", u64, false),
  ("b", u64, false), ("c", u64, false), ("d", u64, false)]
def known : List Stated :=
  [.rel (lt (n "a") (len (n "rows"))), .rel (lt (n "d") (len (n "rows"))), .rel (lt (n "b") (len (at_ "rows" "a"))),
   .rel (lt (n "c") (len (at_ "rows" "a"))), .rel (lt (n "b") (len (at_ "rows" "d"))), .rel (.cmp .ne (n "a") (n "d")),
   .rel (.cmp .ne (n "b") (n "c")), is (cell "a" "b") 5, is (cell "a" "c") 6, is (cell "d" "b") 7, is (len (n "rows")) 8,
   is (len (at_ "rows" "a")) 9]
def before : St := (stateAtEntry stSetting (sig params known)).applyAll
  [.read "va" "a" [], .read "vb" "b" [], .read "vd" "d" [], .read "vw" "w" [], .lit "one" (u 1) u64,
   .form "re" "rows" [.index "va", .index "vb"] (.ref u64) none]
def set (st : St) : St := callContinuation stSetting st (call "setSecond" "q" "re" u64)
#guard derived (set before) (is (cell "a" "c") 6)
#guard derived (set before) (is (cell "d" "b") 7)
#guard derived (set before) (is (len (n "rows")) 8)
#guard derived (set before) (is (len (at_ "rows" "a")) 9)
#guard !derived (set before) (is (cell "a" "b") 5)
/-- `set rows[d][b] = 1;` between. -/
def cellSet : St := before.applyAll [.write "rows" [.index "vd", .index "vb"] (.value "one") "rows1"]
#guard derived (set cellSet) (is (cell "a" "c") 6)
#guard derived (set cellSet) (is (cell "d" "b") 1)
#guard !derived (set cellSet) (is (cell "a" "b") 5)
/-- `set rows[d] = w;` between: another row, so `r` still leads to `rows[a][b]`.
In a container whose slots depend on what it holds, the write may have moved the
element `a` selects, and what a path leads to is then asked of the versions'
places alone. -/
def rowSet : St := before.applyAll [.write "rows" [.index "vd"] (.value "vw") "rows1"]
#guard derived rowSet (is (cell "a" "c") 6)
#guard formedRefusal (set rowSet) (is (cell "a" "c") 6)
#guard formedRefusal (set rowSet) (is (len (n "rows")) 8)
#guard formedRefusal (set rowSet) (is (len (at_ "rows" "a")) 9)
#guard formedRefusal (set rowSet) (is (cell "a" "b") 5)

/-- The same of arrays whose slots are their offsets, as in each type a range is
formed of: the path leads to one place whatever the rows hold. -/
def offsetRows : State KeptFactsTesting.Run.runs :=
  callContinuation KeptFactsTesting.Run.runs ((KeptFactsTesting.Run.entered params known).applyAll
    [.read "va" "a" [], .read "vb" "b" [], .read "vd" "d" [], .read "vw" "w" [], .lit "one" (u 1) u64,
     .form "re" "rows" [.index "va", .index "vb"] (.ref u64) none, .write "rows" [.index "vd"] (.value "vw") "rows1"])
    { callee := "setSecond", values := [], refs := [("q", "re")], ctx := { params := [("q", .ref u64)], written := ["q"] },
      contract := { params := ["q"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
#guard derived offsetRows (is (cell "a" "c") 6)
#guard derived offsetRows (is (len (n "rows")) 8)
#guard derived offsetRows (is (len (at_ "rows" "a")) 9)
#guard !derived offsetRows (is (cell "a" "b") 5)
#guard !derived offsetRows (is (cell "d" "b") 7)

end Rows

/-! ## A variant's field, called through -/

namespace Payloads

def branch (t : Term) : Stated := .rel (.isV t false "Branch")
def bt (t : Term) : Term := .payload t "Branch" "t"
def bc (t : Term) : Term := .payload t "Branch" "c"
/-- `setSecond(q: &e.Branch.t);`. -/
def before : St := (stateAtEntry stSetting (sig [("e", .insn, false)] [branch (n "e"), is (bt (n "e")) 3, is (bc (n "e")) 4])).applyAll
  [.form "re" "e" [.payload "Branch" "t"] (.ref u64) none]
def once : St := callContinuation stSetting before (call "setSecond" "q" "re" u64)
def twice : St := callContinuation stSetting once (again (call "setSecond" "q" "re" u64))
#guard [once, twice].all fun st => derived st (branch (n "e"))
#guard [once, twice].all fun st => derived st (is (bc (n "e")) 4)
#guard [once, twice].all fun st => !derived st (is (bt (n "e")) 3)

/-- `let r = if m < 10 { &e } else { &g };`, both holding `Branch`. -/
def choice (g : String) : St := (ite ((stateAtEntry stSetting (sig [("e", .insn, false), ("g", .insn, false), ("m", u64, false)]
    [branch (n "e"), .rel (.isV (n "g") false g), .rel (le (bc (n "e")) (lit 3)), .rel (le (bc (n "g")) (lit 4))])).applyAll small)
  [.form "ra" "e" [] (.ref .insn) none, .declare "r" "r" "ra" "r1"]
  [.form "rb" "g" [] (.ref .insn) none, .declare "r" "r" "rb" "r2"])
#guard derived (choice "Branch") (branch (deref "r"))
#guard derived (choice "Branch") (.rel (le (bc (deref "r")) (lit 4)))
#guard !derived (choice "Branch") (.rel (le (bc (deref "r")) (lit 3)))
#guard !derived (choice "Jump") (branch (deref "r"))

/-- `ops: &Array<Insn>`: a field of the variant an element holds. -/
def item (x : String) : Term := .index (deref "ops") (n x)
def ops (reqs : List Stated) : St :=
  stateAtEntry stSetting (sig [("ops", .ref (.arr .insn), true), ("i", u64, false), ("v", .ref .insn, true)] reqs)
def bound : Stated := .rel (lt (n "i") (len (deref "ops")))
#guard defined (ops [bound, branch (item "i")]) (bc (item "i"))
#guard !defined (ops [bound]) (bc (item "i"))
#guard !defined (ops [bound, .rel (.isV (item "i") false "Jump")]) (bc (item "i"))
/-! Clauses over the variants of the elements of `ops`, an array the function
holds or the referent of a parameter. -/
def array (viaRef : Bool) (reqs : List Stated) : St :=
  stateAtEntry stSetting (sig [("ops", if viaRef then .ref (.arr .insn) else .arr .insn, viaRef), ("i", u64, false)] reqs)
def el (viaRef : Bool) (x : String) : Term := .index (if viaRef then deref "ops" else n "ops") (n x)
def top (viaRef : Bool) : Term := len (if viaRef then deref "ops" else n "ops")
/-- `i < ops.len`. -/
def under (viaRef : Bool) : Stated := .rel (lt (n "i") (top viaRef))
/-- `forall k in 0..ops.len: ops[k] is Branch`. -/
def branches (viaRef : Bool) : Stated := all "k" (top viaRef) (.isV (el viaRef "k") false "Branch")
/-- `forall k in 0..ops.len when ops[k] is Branch: ops[k].Branch.c <= z`. -/
def clause (viaRef : Bool) (z : Int) (guards : List Rel := [.isV (el viaRef "k") false "Branch"]) : Stated :=
  all "k" (top viaRef) (le (bc (el viaRef "k")) (lit z)) guards
def least (viaRef : Bool) : Stated := all "k" (top viaRef) (ge (bc (el viaRef "k")) (lit 0)) [.isV (el viaRef "k") false "Branch"]
/-- What follows: a clause from itself, its instance at `i`, and the range of a field's type. -/
def follows (viaRef : Bool) : List (List Stated × Stated) :=
  [([branches viaRef], branches viaRef),
   ([under viaRef, branches viaRef], branch (el viaRef "i")),
   ([under viaRef, branches viaRef], .rel (ge (bc (el viaRef "i")) (lit 0))),
   ([clause viaRef 9], clause viaRef 9),
   ([under viaRef, branch (el viaRef "i"), clause viaRef 9], .rel (le (bc (el viaRef "i")) (lit 9))),
   ([], least viaRef)]
#guard (follows false).all fun x => derived (array false x.1) x.2
#guard (follows true)[0]?.any fun x => derived (array true x.1) x.2
#guard (follows true)[1]?.any fun x => derived (array true x.1) x.2
#guard (follows true)[2]?.any fun x => derived (array true x.1) x.2
#guard (follows true)[3]?.any fun x => derived (array true x.1) x.2
#guard (follows true)[4]?.any fun x => derived (array true x.1) x.2
#guard (follows true)[5]?.any fun x => derived (array true x.1) x.2
#guard [false, true].all fun r => !derived (array r [clause r 9]) (clause r 8) && derived (array r [clause r 9]) (clause r 9 []) && !readsDefined (array r [clause r 9]) (clause r 9 []) &&
  !derived (array r [under r, branch (el r "i"), clause r 9]) (.rel (le (bc (el r "i")) (lit 8))) && !derived (array r [under r, branches r]) (.rel (ge (bc (el r "i")) (lit 1)))

/-- `match v^ { .. }`, whose arm says which variant `v^` holds. -/
def matched (reqs : List Stated) (arm : Nat) : St := (ops reqs).applyAll
  [.read "rv" "v" [], .readThrough "vv" "rv" [], .arm "vv" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
def notHalt : Stated := .rel (.isV (deref "v") true "Halt")
#guard derived (matched [notHalt] 1) (branch (deref "v"))
#guard defined (matched [notHalt] 1) (bc (deref "v")) && derived (matched [notHalt] 1) (.rel (ge (bc (deref "v")) (lit 0)))
#guard !defined (matched [notHalt] 0) (bc (deref "v")) && !derived (matched [notHalt] 0) (.rel (ge (bc (deref "v")) (lit 0)))
/-- The same where only the function's effect row, `reads(v)`, names `v^` [STATE-6]. -/
def reading : StateSetting := { stSetting with rowPaths := fun _ x => if x == "v" then [{ path := [] }] else [] }
def armOf (arm : Nat) : State reading := (stateAtEntry reading
    { fn := "f", params := [("v", T.ref .insn, true)], ctx := {}
      contract := { params := ["v"], result := "result", requires := [], ensures := [] } }).applyAll
  [.read "rv" "v" [], .readThrough "vv" "rv" [], .arm "vv" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
#guard derived (armOf 1) (branch (deref "v"))
#guard defined (armOf 1) (bc (deref "v"))
#guard !defined (armOf 0) (bc (deref "v"))

end Payloads

/-! ## Range clauses through a reference parameter -/

namespace Clauses

def on (ty : T) (reqs : List Stated) : St := stateAtEntry stSetting (sig [("v", .ref ty, true), ("i", u64, false), ("p", .ref (.arr u64), true)] reqs)
def owned (reqs : List Stated) : St := stateAtEntry stSetting (sig [("v", .arr u64, false), ("i", u64, false)] reqs)
def four (v : Term) : Stated := .rel (ge (len v) (lit 4))
/-- `forall k in 0..top: v[s] >= 0`. -/
def nonneg (v s : Term) (top : Int := 4) : Stated := all "k" (lit top) (ge (.index v s) (lit 0))
def back : Term := .sub (lit 3) (n "k")
def even : Term := .mul (lit 2) (n "k")
def shift : Term := .add (n "i") (n "k")
def room (v : Term) : Stated := .rel (le (.add (n "i") (lit 4)) (len v))
-- The same read of an array the function holds, beside the one through `v`.
#guard derived (owned [four (n "v")]) (nonneg (n "v") back)
#guard derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back)
-- A conclusion holds where its reads are defined [REL-3]; that each is defined is
-- an obligation of its own, which a longer range does not meet [REL-4].
#guard readsDefined (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back)
#guard derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back 5)
#guard !readsDefined (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back 5)
#guard derived (owned [four (n "v")]) (nonneg (n "v") even 2)
-- `2 * k` takes no odd value, so `v[2 * k]` for each `k` is no `v[m]` for each `m`
-- (`moveOf`): what is known of it is known at the goal's own values of `k`.
#guard derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 2)
#guard derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 3)
#guard derived (on (.arr u64) []) (nonneg (deref "v") even 3)
#guard !readsDefined (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 3)
#guard !derived (on (.arr u64) [four (deref "v")]) (all "k" (lit 3) (ge (.index (deref "v") even) (lit 1)))
#guard derived (owned [room (n "v")]) (nonneg (n "v") shift)
#guard derived (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift)
#guard derived (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift 5)
#guard !readsDefined (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift 5)
-- `v[k + i - 1]` for each `k` in `lo..hi`.
def before (lo hi : Int) : Stated :=
  .range { name := "before", guards := [], concl := [ge (.index (deref "v") (.sub (.add (n "k") (n "i")) (lit 1))) (lit 0)],
           binders := [{ var := "k", lo := lit lo, hi := lit hi }] }
#guard derived (on (.arr u64) [room (deref "v")]) (before 1 5)
#guard derived (on (.arr u64) [room (deref "v")]) (before 0 5) && !readsDefined (on (.arr u64) [room (deref "v")]) (before 0 5)
#guard derived (on (.arr u64) [room (deref "v")]) (before 1 6) && !readsDefined (on (.arr u64) [room (deref "v")]) (before 1 6)

/-- `forall k in 0..v^.len when k + 1 < v^.len: v^[k] <= v^[k + 1]`. -/
def adjacent (op : Cmp := .le) : Stated :=
  all "k" (len (deref "v")) (.cmp op (.index (deref "v") (n "k")) (.index (deref "v") (.add (n "k") (lit 1))))
    [lt (.add (n "k") (lit 1)) (len (deref "v"))]
#guard derived (on (.arr u64) [adjacent]) (adjacent)
#guard !derived (on (.arr u64) [adjacent]) (adjacent .lt)

/-- `forall k in 0..v^.len: v^[k].lo <= v^[k].hi`. -/
def ordered (op : Cmp := .le) : Stated :=
  all "k" (len (deref "v")) (.cmp op (lo (.index (deref "v") (n "k"))) (hi (.index (deref "v") (n "k"))))
#guard derived (on (.arr .pair) [ordered]) (ordered)
#guard !derived (on (.arr .pair) [ordered]) (ordered .lt)

/-- `forall x in 0..v^.len, y in 0..v^[x].len: v^[x][y] <= z`. -/
def cells (z : Int) : Stated :=
  let row := Term.index (deref "v") (n "x")
  .range { name := "cells", guards := [], concl := [le (.index row (n "y")) (lit z)],
           binders := [{ var := "x", lo := lit 0, hi := len (deref "v") }, { var := "y", lo := lit 0, hi := len row }] }
#guard derived (on (.arr (.arr u64)) [cells 5]) (cells 5)
#guard !derived (on (.arr (.arr u64)) [cells 5]) (cells 4)

/-- `forall x in 0..4, y in 0..4 when x != y: v[x] != v[y]`, or another
comparison of the two. -/
def pairs (v : Term) (op : Cmp := .ne) (guards : List Rel := [.cmp .ne (n "x") (n "y")]) : Stated :=
  .range { name := "pairs", guards, concl := [.cmp op (.index v (n "x")) (.index v (n "y"))],
           binders := [{ var := "x", lo := lit 0, hi := lit 4 }, { var := "y", lo := lit 0, hi := lit 4 }] }
#guard derived (owned [four (n "v"), pairs (n "v")]) (pairs (n "v"))
#guard derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v"))
#guard !derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v") .ne [])
#guard derived (on (.arr u64) [four (deref "v"), pairs (deref "v") .eq]) (pairs (deref "v") .eq)
#guard !derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v") .eq)
#guard derived (on (.arr u64) [four (deref "v"), pairs (deref "v") .le]) (pairs (deref "v") .le)
#guard !derived (on (.arr u64) [four (deref "v"), pairs (deref "v") .le]) (pairs (deref "v") .lt)

/-- `forall k in 0..v^.len: v^[k] <= p^[k]`, with `v^.len <= p^.len`. -/
def under (op : Cmp := .le) : Stated := all "k" (len (deref "v")) (.cmp op (.index (deref "v") (n "k")) (.index (deref "p") (n "k")))
def shorter : Stated := .rel (le (len (deref "v")) (len (deref "p")))
#guard derived (on (.arr u64) [shorter, under]) (under)
#guard !derived (on (.arr u64) [shorter, under]) (under .lt)

/-- The definedness of a read under a binder, asked by itself. -/
def definedUnder (st : St) (top : Term) (t : Term) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := top }] t)
#guard definedUnder (on (.arr .pair) []) (len (deref "v")) (lo (.index (deref "v") (n "k")))
#guard !definedUnder (on (.arr .pair) []) (.add (len (deref "v")) (lit 1)) (lo (.index (deref "v") (n "k")))
#guard definedUnder (on (.arr u64) [four (deref "v")]) (lit 4) (.index (deref "v") back)

/-- `v^[i] <= z` from what a clause says of every element below a bound: the
clause reads each of them, `v^[i]` among them [STATE-6]. -/
def chosen (z : Int) : Stated := .rel (le (.index (deref "v") (n "i")) (lit z))
def first (z : Int) : Stated := all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit z))
#guard derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (chosen 5)
#guard !derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (chosen 4)
#guard !derived (on (.arr u64) [four (deref "v"), first 5, .rel (le (n "i") (lit 4))]) (chosen 5)
-- A clause that reads one element says nothing of another.
#guard !derived (on (.arr u64) [four (deref "v"), .rel (le (.index (deref "v") (lit 0)) (lit 5)), .rel (lt (n "i") (lit 4))]) (chosen 5)

/-- `let r = if m < 10 { &xs } else { &ys };`, each element at most 5, and
`let t = if m < 10 { xs } else { ys };`. -/
def upto (x : Term) (z : Int) : Stated := all "k" (len x) (le (.index x (n "k")) (lit z))
def arrays : St := (ite ((stateAtEntry stSetting (sig [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)]
    [upto (n "xs") 5, upto (n "ys") 5, four (n "xs"), four (n "ys")])).applyAll (small ++ [.read "vx" "xs" [], .read "vy" "ys" []]))
  [.form "ra" "xs" [] (.ref (.arr u64)) none, .declare "r" "r" "ra" "r1", .declare "t" "t" "vx" "t1"]
  [.form "rb" "ys" [] (.ref (.arr u64)) none, .declare "r" "r" "rb" "r2", .declare "t" "t" "vy" "t2"])
#guard derived arrays (four (deref "r"))
#guard derived arrays (.rel (ge (.index (deref "r") (lit 3)) (lit 0)))
#guard derived arrays (upto (n "t") 5)
#guard derived arrays (upto (deref "r") 5)
#guard !derived arrays (upto (deref "r") 4)

end Clauses

/-! ## A call that passes on a reference parameter -/

namespace Forwarded

/-- `fn bump(p: &Pair) { bump(p: p); }`. -/
def pair : St := callContinuation stSetting ((stateAtEntry stSetting { sig [("p", .ref .pair, true)]
    [is (lo (deref "p")) 6, is (hi (deref "p")) 7] with fn := "bump" }).applyAll [.read "vp" "p" []]) (call "bump" "p" "vp" .pair)
#guard derived pair (is (hi (deref "p")) 7)
#guard !derived pair (is (lo (deref "p")) 6)

/-- `fn setSecond(q: &Array<Pair>, ..) { bump(p: &q^[i]); }`. -/
def item (x : String) : Term := .index (deref "q") (n x)
def every (f : Term → Term) (z : Int) (guards : List Rel := []) : Stated := all "a" (len (deref "q")) (le (f (item "a")) (lit z)) guards
def start (reqs : List Stated) : St := (stateAtEntry stSetting { sig [("q", .ref (.arr .pair), true), ("i", u64, false), ("j", u64, false)]
    ([.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j"))] ++ reqs)
    with fn := "setSecond" }).applyAll [.read "vi" "i" [], .lit "one" (u 1) u64]
def element (reqs : List Stated) : St :=
  callContinuation stSetting ((start reqs).applyAll [.form "re" "q^" [.index "vi"] (.ref .pair) none]) (call "bump" "p" "re" .pair)
def known : List Stated := [is (hi (item "i")) 7, is (lo (item "j")) 6, is (lo (item "i")) 6, is (len (deref "q")) 9]
#guard derived (element known) (is (hi (item "i")) 7)
#guard derived (element known) (is (lo (item "j")) 6)
#guard derived (element known) (is (len (deref "q")) 9)
#guard !derived (element known) (is (lo (item "i")) 6)
#guard derived (element [every hi 5, every lo 5]) (every hi 5)
#guard !derived (element [every hi 5, every lo 5]) (every hi 4)
#guard !derived (element [every hi 5, every lo 5]) (every lo 5)
#guard derived (element [every hi 5, every lo 5]) (every lo 5 [.cmp .ne (n "a") (n "i")])

/-- `loop invariant forall a in 0..q^.len: q^[a].lo <= 5 { set q^[i].lo = 1; }`: what
the next header input owes. -/
def loop : St := header stSetting ObligationProblem.derives (start [every lo 5])
  { name := "L", writes := [("q^", { path := [.index "*", .field "lo"] })],
    invariants := [match every lo 5 with | .range c => .range c | .rel r => .rel "r" r] }
#guard derived loop (every lo 5)
#guard !derived loop (every lo 4)
def body : St := loop.applyAll [.write "q^" [.index "vi", .field "lo"] (.value "one") "q1"]
#guard derived body (every lo 5)
#guard !derived body (every lo 4)

/-- `let r = if m < 10 { &q^[i] } else { &q^[j] };`, then the call. -/
def choice : St :=
  let st := (stateAtEntry stSetting { sig [("q", .ref (.arr .pair), true), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    ([.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j"))] ++ known)
    with fn := "setSecond" }).applyAll (small ++ [.read "vi" "i" [], .read "vj" "j" []])
  callContinuation stSetting ((ite st
    [.form "ra" "q^" [.index "vi"] (.ref .pair) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "q^" [.index "vj"] (.ref .pair) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)
#guard derived choice (is (hi (item "i")) 7)
#guard derived choice (is (len (deref "q")) 9)
#guard !derived choice (is (lo (item "i")) 6)
#guard !derived choice (is (lo (item "j")) 6)

end Forwarded

/-! ## A row that names one element of its parameter

`setAt(p: &xs, i: vi)`, whose row is `writes(p[i])`. The length is kept even
when the two indices may coincide. The bound on the other element needs the
separation [STATE-3] (#2093). -/

namespace RowElement

def written (extra : List Stated) : St := callContinuation stSetting ((stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false), ("j", u64, false)]
    ([.rel (lt (n "i") (len (n "xs"))), .rel (lt (n "j") (len (n "xs"))), is (at_ "xs" "j") 5,
     is (at_ "xs" "i") 5, is (len (n "xs")) 9] ++ extra))).applyAll [.read "vi" "i" [], .form "rx" "xs" [] (.ref (.arr u64)) none])
  { call "setAt" "p" "rx" (.arr u64) with
    values := [("i", "vi")], ctx := { params := [("p", .ref (.arr u64)), ("i", u64)], written := ["p"] }
    contract := { params := ["p", "i"], result := "result", requires := [], ensures := [] } }

def st := written [.rel (.cmp .ne (n "i") (n "j"))]

#guard derived st (is (at_ "xs" "j") 5)
#guard derived st (is (len (n "xs")) 9)
#guard !derived st (is (at_ "xs" "i") 5)
#guard derived (written []) (is (len (n "xs")) 9)
#guard !derived (written []) (is (at_ "xs" "j") 5)

end RowElement

/-! ## A later branch between the choice of a target and its use

`w` is `{6, 7, _}` and `z` is `{6, 8, _}`, `r` leads to one of them by `m`, and a
second `if`, by `k`, changes something after it. -/

namespace Later

open Chosen (to set_ atMost reads copies tight copy)

def fork : St := (stateAtEntry stSetting (sig [("m", u64, false), ("k", u64, false), ("w", .pair, false), ("z", .pair, false)]
    [is (lo (n "w")) 6, is (lo (n "z")) 6, is (hi (n "w")) 7, is (hi (n "z")) 8])).applyAll
  (small ++ [.read "vk" "k" [], .row "inner" "<" ["vk", "ten"] T.bool, .lit "one" (u 1) u64])
def st : St := (ite fork (to "w") (to "z")).applyAll [.read "vr" "r" []]
/-- `if k < 10 { .. }`. -/
def later (by_ : String) (step : St → St) (st : St) : St :=
  join stSetting "K" st [step (st.applyAll [.branch by_ true "then2"]), st.applyAll [.branch by_ false "else2"]]
def acts (as : List (Act stSetting)) (st : St) : St := st.applyAll as
def bump (st : St) : St := callContinuation stSetting st (call "bump" "p" "vr" .pair)
def rebump (st : St) : St := callContinuation stSetting st (again (call "bump" "p" "vr" .pair))

/-- `if k < 10 { set w.secret = 1; }`. -/
def beside : St := later "inner" (acts [set_ "w" "secret" "one" "w1"]) st
#guard reads beside 6 8
#guard copies beside 6 8
#guard tight beside 6 8
/-- `if k < 10 { set w.hi = 1; }`. -/
def lowered : St := later "inner" (acts [set_ "w" "hi" "one" "w1"]) st
#guard reads lowered 6 8
#guard copies lowered 6 8
#guard tight lowered 6 8
/-- `if m < 10 { set w.hi = 1; }`, by the condition that chose the target. -/
def same : St := later "small" (acts [set_ "w" "hi" "one" "w1"]) st
#guard reads same 6 8
#guard copies same 6 8
#guard tight same 6 8
/-- `if k < 10 { set r^.secret = 1; }`. -/
def through : St := later "inner" (acts [.through "vr" [.field "secret"] (.value "one") "g1"]) st
#guard derived through (is (hi (n "w")) 7) && derived through (is (hi (n "z")) 8)
#guard reads through 6 8
#guard copies through 6 8
#guard tight through 6 8
/-- `if k < 10 { bump(p: r); }`. -/
def called : St := later "inner" bump st
#guard derived called (is (hi (n "w")) 7) && derived called (is (hi (n "z")) 8)
#guard derived called (atMost (hi (deref "r")) 8)
#guard derived (copy called "hi") (atMost (n "c") 8)
#guard !derived called (atMost (hi (deref "r")) 7)
#guard !derived called (is (lo (n "w")) 6) && !derived called (atMost (lo (deref "r")) 6)
/-- `bump(p: r);` after the branch. -/
def after : St := bump beside
#guard derived after (is (hi (n "w")) 7) && derived after (is (hi (n "z")) 8)
#guard derived after (atMost (hi (deref "r")) 8)
#guard !derived after (is (lo (n "w")) 6) && !derived after (is (lo (n "z")) 6)
def both : St := rebump called
#guard derived both (is (hi (n "w")) 7) && derived both (is (hi (n "z")) 8)
#guard !derived both (is (lo (n "w")) 6) && !derived both (is (lo (n "z")) 6)
/-- The header of a loop that writes `w.lo`. -/
def head : St := header stSetting (fun _ _ => false) st { name := "L", writes := [("w", { path := [.field "lo"] })] }
#guard derived head (atMost (hi (deref "r")) 8)
#guard derived (copy head "hi") (atMost (n "c") 8)
#guard !derived head (atMost (hi (deref "r")) 7) && !derived head (atMost (lo (deref "r")) 6)

/-- The same between a reference to one of two elements and a call. -/
def elements : St :=
  Elements.bump (later "inner" (acts [Elements.set_ "vd" "one" "ws1"])
    (Elements.st.applyAll [.row "inner" "<" ["vd", "ten"] T.bool]))
#guard Elements.kept.all (derived elements)
#guard Elements.lost.all (!derived elements ·)

/-! `q` is chosen by `k` as `r` is by `m`, of the same two roots. -/

/-- `let r = if m < 10 { &w } else { &z }; let q = if k < 10 { &w } else { &z };`. -/
def two : St :=
  (join stSetting "K" st
    [st.applyAll [.branch "inner" true "then2", .form "qw" "w" [] (.ref .pair) none, .declare "q" "q" "qw" "q1"],
     st.applyAll [.branch "inner" false "else2", .form "qz" "z" [] (.ref .pair) none, .declare "q" "q" "qz" "q2"]]).applyAll [.read "vq" "q" []]
/-- `set q^.secret = 1;`. -/
def viaOther : St := two.applyAll [.through "vq" [.field "secret"] (.value "one") "g1"]
#guard derived viaOther (is (hi (n "w")) 7) && derived viaOther (is (hi (n "z")) 8)
#guard reads viaOther 6 8
#guard copies viaOther 6 8
#guard tight viaOther 6 8
/-- `bump(p: q);`, and `bump(p: r);` after it. -/
def callOther : St := callContinuation stSetting two (call "bump" "p" "vq" .pair)
#guard derived callOther (is (hi (n "w")) 7) && derived callOther (is (hi (n "z")) 8)
#guard derived callOther (atMost (hi (deref "r")) 8)
#guard derived (copy callOther "hi") (atMost (n "c") 8)
#guard !derived callOther (atMost (hi (deref "r")) 7) && !derived callOther (atMost (lo (deref "r")) 6)
#guard derived (rebump callOther) (is (hi (n "w")) 7) && derived (rebump callOther) (is (hi (n "z")) 8)
#guard !derived (rebump callOther) (is (lo (n "w")) 6) && !derived (rebump callOther) (is (lo (n "z")) 6)
/-- `set r^.secret = 1;` twice. -/
def again2 : St := st.applyAll [.through "vr" [.field "secret"] (.value "one") "g1", .through "vr" [.field "secret"] (.value "one") "g2"]
#guard reads again2 6 8
#guard copies again2 6 8
#guard tight again2 6 8

/-- A call through `&w` itself after `if k < 10 { set w.secret = 1; }`. -/
def direct (s : St) : St := callContinuation stSetting (s.applyAll [.form "rd" "w" [] (.ref .pair) none]) (call "bump" "p" "rd" .pair)
#guard derived (direct beside) (is (hi (n "w")) 7) && derived (direct beside) (is (hi (n "z")) 8)
#guard !derived (direct beside) (is (lo (n "w")) 6)
#guard derived (direct through) (is (hi (n "w")) 7) && derived (direct through) (is (hi (n "z")) 8)
#guard !derived (direct through) (is (lo (n "w")) 6)
/-- The branch alone, read in the root. -/
def plainJoin : St := later "inner" (acts [set_ "w" "secret" "one" "w1"]) fork
#guard derived plainJoin (is (hi (n "w")) 7)
#guard !derived plainJoin (is (hi (n "w")) 6)
/-- And a second one, with no reference. -/
def joinTwice : St := join stSetting "K2" plainJoin
  [plainJoin.applyAll [.branch "small" true "t3", set_ "w" "secret" "one" "w2"], plainJoin.applyAll [.branch "small" false "e3"]]
#guard derived joinTwice (is (hi (n "w")) 7) && derived joinTwice (is (lo (n "w")) 6)
#guard !derived joinTwice (is (hi (n "w")) 6)
/-- The second branch changes `w.hi`: only what both of its paths hold is known. -/
def joinLowered : St := join stSetting "K2" plainJoin
  [plainJoin.applyAll [.branch "small" true "t3", set_ "w" "hi" "one" "w2"], plainJoin.applyAll [.branch "small" false "e3"]]
#guard derived joinLowered (atMost (hi (n "w")) 7) && derived joinLowered (is (lo (n "w")) 6)
#guard !derived joinLowered (is (hi (n "w")) 7) && !derived joinLowered (atMost (hi (n "w")) 6)

end Later

/-! ## More subscripts and variants through a reference parameter -/

namespace Forms

open Clauses (on owned four room first)
open Payloads (branch bt bc clause)

def vs (viaRef : Bool) : Term := if viaRef then deref "v" else n "v"
def over (viaRef : Bool) (reqs : List Stated) : St := if viaRef then on (.arr u64) reqs else owned reqs
def at' (r : Bool) (i : Term) : Term := .index (vs r) i
def pos (t : Term) : Rel := ge t (lit 0)
def clause2 (x y : Int) (concl : List Rel) : Stated :=
  .range { name := "two", guards := [], concl, binders := [{ var := "x", lo := lit 0, hi := lit x }, { var := "y", lo := lit 0, hi := lit y }] }

/-- `forall k in 0..4: v[k] <= v[3 - k]`. -/
def mirrored (r : Bool) (op : Cmp := .le) : Stated := all "k" (lit 4) (.cmp op (at' r (n "k")) (at' r (.sub (lit 3) (n "k"))))
#guard derived (over false [four (vs false), mirrored false]) (mirrored false)
#guard derived (over true [four (vs true), mirrored true]) (mirrored true)
#guard !derived (over true [four (vs true), mirrored true]) (mirrored true .lt)
/-- `forall k in 0..4: v[3 - k] <= z` from `forall k in 0..4: v[k] <= 5`. -/
def reversed (r : Bool) (z : Int) : Stated := all "k" (lit 4) (le (at' r (.sub (lit 3) (n "k"))) (lit z))
def firstOf (r : Bool) : Stated := all "k" (lit 4) (le (at' r (n "k")) (lit 5))
#guard derived (over false [four (vs false), firstOf false]) (reversed false 5)
#guard derived (over true [four (vs true), firstOf true]) (reversed true 5)
#guard !derived (over true [four (vs true), firstOf true]) (reversed true 4)
/-- `forall k in 0..4: v[i + k] >= 0, v[3 - k] >= 0`. -/
def twoForms (r : Bool) : Stated :=
  .range { name := "forms", guards := [], binders := [{ var := "k", lo := lit 0, hi := lit 4 }],
           concl := [pos (at' r (.add (n "i") (n "k"))), pos (at' r (.sub (lit 3) (n "k")))] }
#guard derived (over false [four (vs false), room (vs false)]) (twoForms false)
#guard derived (over true [four (vs true), room (vs true)]) (twoForms true)
#guard derived (over true [four (vs true)]) (twoForms true) && !readsDefined (over true [four (vs true)]) (twoForms true)
/-- `forall k in 0..4: v[i - k] >= 0`, `3 <= i < v.len`. -/
def down (r : Bool) (top : Int := 4) : Stated := all "k" (lit top) (pos (at' r (.sub (n "i") (n "k"))))
def high (r : Bool) : List Stated := [.rel (lt (n "i") (len (vs r))), .rel (ge (n "i") (lit 3))]
#guard derived (over false (high false)) (down false)
#guard derived (over true (high true)) (down true)
#guard derived (over true (high true)) (down true 5) && !readsDefined (over true (high true)) (down true 5)
/-- `forall k in 0..9 when i + k < v.len: v[i + k] >= 0`. -/
def guarded (r : Bool) (op : Cmp := .lt) : Stated :=
  all "k" (lit 9) (pos (at' r (.add (n "i") (n "k")))) [.cmp op (.add (n "i") (n "k")) (len (vs r))]
#guard derived (over false []) (guarded false)
#guard derived (over true []) (guarded true)
#guard derived (over true []) (guarded true .le)
/-- `forall x in 0..2, y in 0..2: v[x + y] >= 0`, `v.len >= 4`. -/
def summed (r : Bool) : Stated := clause2 2 2 [pos (at' r (.add (n "x") (n "y")))]
#guard derived (over false [four (vs false)]) (summed false)
#guard derived (over true [four (vs true)]) (summed true) && readsDefined (over true [four (vs true)]) (summed true)
#guard derived (over true []) (summed true) && !readsDefined (over true []) (summed true)
#guard !derived (over true [four (vs true)]) (clause2 2 2 [ge (at' true (.add (n "x") (n "y"))) (lit 1)])
/-- Each conclusion of a clause holds where its own reads are defined, whatever the
others' are, and one that fails there is one the clause fails by. -/
def apart (z : Int) : Stated := clause2 9 2 [pos (at' true (.add (n "x") (n "y"))), le (at' true (n "x")) (lit z)]
#guard derived (over true [four (vs true), all "k" (len (vs true)) (le (at' true (n "k")) (lit 5))]) (apart 5)
#guard !derived (over true [four (vs true), all "k" (len (vs true)) (le (at' true (n "k")) (lit 5))]) (apart 4)

/-- At the only tuple, slot zero holds zero and slot one is absent.
Each conclusion has its own definedness condition [REL-4]. -/
def singletonZero : St := over true [is (len (vs true)) 1, is (at' true (lit 0)) 0]
def separately (swap : Bool) (z : Int) : Stated :=
  let here := ge (at' true (n "k")) (lit z)
  let past := ge (at' true (.add (n "k") (lit 1))) (lit 1)
  .range { name := "separate", binders := [{ var := "k", lo := lit 0, hi := lit 1 }],
           guards := [], concl := if swap then [past, here] else [here, past] }
#guard singletonZero.WellFormed && derived singletonZero (is (at' true (lit 0)) 0)
#guard [false, true].all fun swap => derived singletonZero (separately swap 0)
#guard [false, true].all fun swap => !derived singletonZero (separately swap 1)
#guard !readsDefined singletonZero (separately false 0)
-- An absent guard read disables the conclusion. A range end must still exist.
#guard derived singletonZero (all "k" (lit 1) (ge (at' true (n "k")) (lit 1))
  [pos (at' true (.add (n "k") (lit 1)))])
#guard !derived singletonZero (all "k" (at' true (lit 1)) (pos (at' true (n "k"))))

/-- `forall k in 0..4: v^[i + k] <= p^[k]`, a run of one parameter and another. -/
def copied (op : Cmp := .le) : Stated := all "k" (lit 4) (.cmp op (.index (deref "v") (.add (n "i") (n "k"))) (.index (deref "p") (n "k")))
def rooms : List Stated := [room (deref "v"), four (deref "p")]
#guard derived (on (.arr u64) (rooms ++ [copied])) (copied)
#guard !derived (on (.arr u64) (rooms ++ [copied])) (copied .lt)
#guard derived (on (.arr u64) (rooms ++ [copied .eq])) (copied .eq)
#guard derived (on (.arr u64) (rooms ++ [copied .eq])) (copied .le)

/-- `forall k in 0..9 when k < v.len: v[k] <= z`. -/
def short (r : Bool) (c : Rel) (op : Cmp := .lt) : Stated := all "k" (lit 9) c [.cmp op (n "k") (len (vs r))]
def cap (r : Bool) (z : Int) : Rel := le (at' r (n "k")) (lit z)
#guard derived (over false []) (short false (pos (at' false (n "k"))))
#guard derived (over true []) (short true (pos (at' true (n "k"))))
#guard derived (over true []) (short true (pos (at' true (n "k"))) .le)
#guard !derived (over true []) (short true (ge (at' true (n "k")) (lit 1)) .le)
#guard derived (over false [short false (cap false 5)]) (short false (cap false 5))
#guard derived (over true [short true (cap true 5)]) (short true (cap true 5))
#guard !derived (over true [short true (cap true 5)]) (short true (cap true 4))
#guard derived (over true [short true (cap true 5), .rel (ge (len (vs true)) (lit 0))]) (short true (cap true 5))
#guard derived (over true [short true (cap true 5), .rel (lt (n "i") (len (vs true))), .rel (lt (n "i") (lit 9))]) (.rel (le (at' true (n "i")) (lit 5)))
#guard derived (over true [.rel (ge (len (vs true)) (lit 0))]) (guarded true)

/-! ### An element a clause reads under its binder -/

def inLen : Stated := .rel (lt (n "i") (len (deref "v")))
def los : Stated := all "k" (len (deref "v")) (le (lo (.index (deref "v") (n "k"))) (lit 5))
def one (f : Term → Term) (z : Int) : Stated := .rel (le (f (.index (deref "v") (n "i"))) (lit z))
#guard derived (on (.arr .pair) [inLen, los]) (one lo 5)
#guard !derived (on (.arr .pair) [inLen, los]) (one lo 4)
#guard !derived (on (.arr .pair) [inLen, los]) (one hi 5)
#guard !derived (on (.arr .pair) [los]) (one lo 5)
/-- `v^[i][i]` from the clause over each `v^[x][y]`. -/
def cell (z : Int) : Stated := .rel (le (.index (.index (deref "v") (n "i")) (n "i")) (lit z))
def cellIn : List Stated := [inLen, .rel (lt (n "i") (len (.index (deref "v") (n "i")))), Clauses.cells 5]
#guard derived (on (.arr (.arr u64)) cellIn) (cell 5)
#guard !derived (on (.arr (.arr u64)) cellIn) (cell 4)
/-- `v^[p^[i]] <= 5`, `p^[i] < 4`. -/
def via (z : Int) : Stated := .rel (le (.index (deref "v") (.index (deref "p") (n "i"))) (lit z))
def viaIn : List Stated := [four (deref "v"), .rel (lt (n "i") (len (deref "p"))), .rel (lt (.index (deref "p") (n "i")) (lit 4)), first 5]
#guard derived (on (.arr u64) viaIn) (via 5)
#guard !derived (on (.arr u64) viaIn) (via 4)
-- `entry(v^[i]) <= 5`.
#guard derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (.rel (le (.entry (.index (deref "v") (n "i"))) (lit 5)))
#guard !derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (.rel (le (.entry (.index (deref "v") (n "i"))) (lit 4)))

/-! ### Variants -/

def ops (r : Bool) (reqs : List Stated) : St := Payloads.array r reqs
def isNot (r : Bool) (x v : String) : Rel := .isV (Payloads.el r x) true v
/-- `forall k in 0..ops.len: ops[k] is not Halt`. -/
def noHalt (r : Bool) : Stated := all "k" (Payloads.top r) (isNot r "k" "Halt")
#guard derived (ops false [Payloads.under false, noHalt false, .rel (isNot false "i" "Jump")]) (branch (Payloads.el false "i"))
#guard derived (ops true [Payloads.under true, noHalt true, .rel (isNot true "i" "Jump")]) (branch (Payloads.el true "i"))
#guard !derived (ops true [Payloads.under true, noHalt true]) (branch (Payloads.el true "i"))
/-- `forall k in 0..ops.len when ops[k] is not Halt, ops[k] is not Jump: ops[k].Branch.c >= 0`. -/
def excluded (r : Bool) (gs : List String) : Stated := all "k" (Payloads.top r) (pos (bc (Payloads.el r "k"))) (gs.map (isNot r "k"))
#guard derived (ops false []) (excluded false ["Halt", "Jump"])
#guard derived (ops true []) (excluded true ["Halt", "Jump"])
-- A `Jump` has no `Branch.c`: the clause holds where that is read, and its read is not defined.
#guard derived (ops true []) (excluded true ["Halt"]) && !readsDefined (ops true []) (excluded true ["Halt"])

/-- `setSecond(q: &q^[i].Branch.t);`, a variant's field of an element of a parameter's referent. -/
def item (x : String) : Term := .index (deref "q") (n x)
def through : St := callContinuation stSetting ((stateAtEntry stSetting { sig [("q", .ref (.arr .insn), true), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j")),
     branch (item "i"), branch (item "j"), is (bc (item "i")) 4, is (bt (item "i")) 3, is (bt (item "j")) 5]
    with fn := "setSecond" }).applyAll [.read "vi" "i" [], .form "re" "q^" [.index "vi", .payload "Branch" "t"] (.ref u64) none])
  (call "setSecond" "q" "re" u64)
#guard derived through (branch (item "i")) && derived through (branch (item "j"))
#guard derived through (is (bc (item "i")) 4)
#guard derived through (is (bt (item "j")) 5)
#guard !derived through (is (bt (item "i")) 3)

/-- `let r = if m < 10 { &ops[i] } else { &ops[j] };`, both holding `Branch`. -/
def chosen (g : String) : St := (ite ((stateAtEntry stSetting (sig [("ops", .arr .insn, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ops"))), .rel (lt (n "j") (len (n "ops"))), branch (at_ "ops" "i"), .rel (.isV (at_ "ops" "j") false g),
     .rel (le (bc (at_ "ops" "i")) (lit 3)), .rel (le (bc (at_ "ops" "j")) (lit 4))])).applyAll (small ++ [.read "vi" "i" [], .read "vj" "j" []]))
  [.form "ra" "ops" [.index "vi"] (.ref .insn) none, .declare "r" "r" "ra" "r1"]
  [.form "rb" "ops" [.index "vj"] (.ref .insn) none, .declare "r" "r" "rb" "r2"])
#guard derived (chosen "Branch") (branch (deref "r"))
#guard derived (chosen "Branch") (.rel (le (bc (deref "r")) (lit 4)))
#guard !derived (chosen "Branch") (.rel (le (bc (deref "r")) (lit 3)))
#guard !derived (chosen "Jump") (branch (deref "r"))

end Forms

/-! ## Reads in a clause that name no binder, or not every one -/

namespace Closed

open Clauses (on four)
open Forms (vs at' over cap)

/-- `forall k in 0..v.len: v[0] <= v[k]`: the first is the least. -/
def least (r : Bool) (op : Cmp := .le) : Stated := all "k" (len (vs r)) (.cmp op (at' r (lit 0)) (at' r (n "k")))
#guard derived (over false [least false]) (least false)
#guard derived (over true [least true]) (least true)
#guard !derived (over true [least true]) (least true .lt)
/-- `forall k in 0..v.len: v[k] <= v[v.len - 1]`: the last is the greatest. -/
def greatest (r : Bool) (op : Cmp := .le) : Stated := all "k" (len (vs r)) (.cmp op (at' r (n "k")) (at' r (.sub (len (vs r)) (lit 1))))
#guard derived (over false [greatest false]) (greatest false)
#guard derived (over true [greatest true]) (greatest true)
#guard !derived (over true [greatest true]) (greatest true .lt)
/-- `forall k in 0..9 when k < v.len, v[0] <= 3: v[k] <= z`. -/
def ifFirst (r : Bool) (z : Int) (gs : List Rel := [lt (n "k") (len (vs r)), le (at' r (lit 0)) (lit 3)]) : Stated := all "k" (lit 9) (cap r z) gs
#guard derived (over false [four (vs false), ifFirst false 5]) (ifFirst false 5)
#guard derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 5)
#guard !derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 4)
#guard !derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 5 [lt (n "k") (len (vs true))])
/-- `forall x in 0..9, y in 0..9 when x < y, y < v.len: v[x] <= v[y]`. -/
def sorted (r : Bool) (op : Cmp := .le) : Stated :=
  .range { name := "sorted", guards := [lt (n "x") (n "y"), lt (n "y") (len (vs r))], concl := [.cmp op (at' r (n "x")) (at' r (n "y"))],
           binders := [{ var := "x", lo := lit 0, hi := lit 9 }, { var := "y", lo := lit 0, hi := lit 9 }] }
#guard derived (over false [sorted false]) (sorted false)
#guard derived (over true [sorted true]) (sorted true)
#guard !derived (over true [sorted true]) (sorted true .lt)
/-- `forall k in 0..9 when k < v^.len, k < p^.len: v^[k] <= p^[k]`. -/
def pointwise (op : Cmp := .le) (gs : List Rel := [lt (n "k") (len (deref "v")), lt (n "k") (len (deref "p"))]) : Stated :=
  all "k" (lit 9) (.cmp op (.index (deref "v") (n "k")) (.index (deref "p") (n "k"))) gs
#guard derived (on (.arr u64) [pointwise]) (pointwise)
#guard !derived (on (.arr u64) [pointwise]) (pointwise .lt)
-- With one guard the clause holds where `p^[k]` is defined, and says nothing of where that is.
#guard derived (on (.arr u64) [pointwise]) (pointwise .le [lt (n "k") (len (deref "v"))]) &&
  !readsDefined (on (.arr u64) [pointwise]) (pointwise .le [lt (n "k") (len (deref "v"))])

end Closed

/-! ## Many choices one after another, and inside each other

`w` is `{6, 7, _}` and `z` is `{6, 8, _}`, each `if` has a condition of its own, and
a part no step on any path changes is one value throughout [STATE-3, STATE-4, STATE-5]. -/

namespace Chains

open Chosen (to set_ atMost reads copies tight copy)

def flags : List String := (List.range 8).map fun i => s!"n{i}"
/-- `if n_i < 10 { yes } else { no }`, the `i`-th choice, `n_i` a parameter of its own. -/
def iff (i : Nat) (yes no : St → St) (st : St) : St :=
  let st := st.applyAll [.read s!"vn{i}" s!"n{i}" [], .row s!"flag{i}" "<" [s!"vn{i}", "ten"] T.bool]
  join stSetting s!"C{i}" st [yes (st.applyAll [.branch s!"flag{i}" true s!"t{i}"]), no (st.applyAll [.branch s!"flag{i}" false s!"e{i}"])]
def acts (as : List (Act stSetting)) (st : St) : St := st.applyAll as
def through (f v ver : String) : Act stSetting := .through "vr" [.field f] (.value v) ver
def bump (i : Nat) (st : St) : St :=
  callContinuation stSetting st { call "bump" "p" "vr" .pair with result := s!"b{i}", site := s!"call{i}" }
def start : St := (ite ((stateAtEntry stSetting (sig ([("m", u64, false), ("w", .pair, false), ("z", .pair, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (lo (n "w")) 6, is (lo (n "z")) 6, is (hi (n "w")) 7, is (hi (n "z")) 8])).applyAll (small ++ [.lit "one" (u 1) u64])) (to "w") (to "z")).applyAll
  [.read "vr" "r" []]
def w7z8 (st : St) : Bool := derived st (is (hi (n "w")) 7) && derived st (is (hi (n "z")) 8)
def w6z7 (st : St) : Bool := !derived st (is (hi (n "w")) 6) && !derived st (is (hi (n "z")) 7)

/-- `m` times `if .. { set w.secret = 1; }`. -/
def chain (m : Nat) (st : St) : St := (List.range m).foldl (fun st i => iff i (acts [set_ "w" "secret" "one" s!"w{i + 1}"]) id st) st
#guard w7z8 (chain 3 start) && w6z7 (chain 3 start)
#guard reads (chain 3 start) 6 8
#guard copies (chain 1 start) 6 8
#guard copies (chain 2 start) 6 8
#guard derived (copy (chain 2 start) "hi") (atMost (n "c") 8)
#guard derived (copy (chain 2 start) "lo") (atMost (n "c") 6)
#guard derived (copy (chain 3 start) "hi") (atMost (n "c") 8)
#guard tight (chain 3 start) 6 8
#guard w7z8 (chain 7 start)
#guard derived (chain 7 start) (atMost (hi (deref "r")) 8)
#guard !derived (chain 7 start) (atMost (hi (deref "r")) 7)
/-- `m` times `if .. { set r^.secret = 1; }`, and `m` times `if .. { bump(p: r); }`. -/
def chainR (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [through "secret" "one" s!"g{i}"]) id st) start
def chainB (m : Nat) : St := (List.range m).foldl (fun st i => iff i (bump i) id st) start
#guard w7z8 (chainR 3) && reads (chainR 3) 6 8
#guard copies (chainR 1) 6 8
#guard copies (chainR 2) 6 8
#guard tight (chainR 3) 6 8
#guard w7z8 (chainB 3) && derived (chainB 3) (atMost (hi (deref "r")) 8)
#guard !derived (chainB 3) (atMost (hi (deref "r")) 7) && !derived (chainB 3) (is (lo (n "w")) 6)
#guard derived (chainR 6) (atMost (hi (deref "r")) 8)
#guard derived (chainB 6) (atMost (hi (deref "r")) 8)

/-- An `if` inside each arm of an `if`, each writing through `r` or calling. -/
def inside : St := iff 0 (fun st => iff 1 (acts [through "secret" "one" "g1"]) (bump 1) st)
  (fun st => iff 2 (acts [set_ "w" "secret" "one" "w2"]) (acts [set_ "z" "lo" "one" "z2"]) st) start
#guard w7z8 inside
#guard derived inside (atMost (hi (deref "r")) 8)
#guard derived (copy inside "hi") (atMost (n "c") 8)
#guard w6z7 inside && !derived inside (atMost (hi (deref "r")) 7) && !derived inside (is (lo (n "w")) 6) && !derived inside (is (lo (n "z")) 6)
/-- The same where one of the four paths changes `w.hi`. -/
def insideHi : St := iff 0 (fun st => iff 1 (acts [set_ "w" "hi" "one" "w1"]) (bump 1) st)
  (fun st => iff 2 (acts [set_ "w" "secret" "one" "w2"]) id st) start
#guard derived insideHi (atMost (hi (n "w")) 7) && derived insideHi (is (hi (n "z")) 8)
#guard !derived insideHi (is (hi (n "w")) 7) && !derived insideHi (atMost (hi (n "w")) 6)

/-! Loops between branches, and branches in a loop's body. -/
def loop (l : String) (ws : List (String × ChangedPlace)) (st : St) : St := header stSetting (fun _ _ => false) st { name := l, writes := ws }
def secrets : List (String × ChangedPlace) := [("w", { path := [.field "secret"] }), ("z", { path := [.field "secret"] })]
def los : List (String × ChangedPlace) := [("w", { path := [.field "lo"] }), ("z", { path := [.field "lo"] })]
def between : St := loop "L2" los (iff 1 (acts [through "secret" "one" "g1"]) id (loop "L1" secrets (chain 1 start)))
#guard w7z8 between && derived between (atMost (hi (deref "r")) 8)
#guard derived (copy between "hi") (atMost (n "c") 8)
#guard w6z7 between && !derived between (atMost (hi (deref "r")) 7) && !derived between (is (lo (n "w")) 6)
/-- `loop { if .. { bump(p: r); } if .. { set r^.secret = 1; } }`, after its body. -/
def body : St := iff 1 (acts [through "secret" "one" "g1"]) id (iff 0 (bump 0) id (loop "L" (secrets ++ los) start))
#guard w7z8 body && derived body (atMost (hi (deref "r")) 8)
#guard w6z7 body && !derived body (atMost (hi (deref "r")) 7) && !derived body (is (lo (n "z")) 6)
/-- A loop that changes `w.hi` between two branches that do not. -/
def loopHi : St := iff 1 (acts [set_ "w" "secret" "one" "w9"]) id (loop "L" [("w", { path := [.field "hi"] })] (chain 1 start))
#guard derived loopHi (is (lo (n "w")) 6) && derived loopHi (is (hi (n "z")) 8)
#guard !derived loopHi (is (hi (n "w")) 7)

/-! A change of the field itself, before or after steps beside it: what both ways of
a join give of it is kept at the next join [DER-1]. -/
def early : St := chain 3 (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id start)
#guard derived early (atMost (hi (n "w")) 7) && derived early (atMost (hi (deref "r")) 8)
#guard !derived early (is (hi (n "w")) 7) && !derived early (is (hi (n "w")) 1)
def late : St := iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start)
#guard derived late (atMost (hi (n "w")) 7)
#guard derived late (atMost (hi (deref "r")) 8)
#guard derived (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 1 start)) (atMost (hi (deref "r")) 8)
#guard derived (iff 6 (acts [set_ "w" "secret" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start))) (atMost (hi (n "w")) 7)
#guard derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id start)) (atMost (hi (n "w")) 7)
#guard derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start))) (atMost (hi (n "w")) 7)
#guard !derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start))) (atMost (hi (n "w")) 6)
#guard !derived late (is (hi (n "w")) 7) && !derived late (atMost (hi (deref "r")) 7)
/-- Each arm of one `if` writes `w.hi`, both the same number. -/
def equal : St := chain 2 (iff 5 (acts [set_ "w" "hi" "one" "v5"]) (acts [set_ "w" "hi" "one" "v6"]) start)
#guard derived equal (is (hi (n "w")) 1)
#guard !derived equal (is (hi (n "w")) 7)

/-! Copies: `let t = w;`, `set w = t;` and `let t = r^;` among the branches. A write to
one field of the last leaves the others. -/
def snapshot (x : String) (v ver : String) : List (Act stSetting) := [.read v x [], .declare "t" "t" v ver]
def copied : St := iff 5 (acts [.write "t" [.field "secret"] (.value "one") "t5"]) id ((chain 2 start).applyAll (snapshot "w" "vt" "t0"))
#guard derived copied (is (hi (n "t")) 7) && derived copied (is (lo (n "t")) 6)
#guard !derived copied (is (hi (n "t")) 8)
def back : St := chain 2 ((iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (start.applyAll (snapshot "w" "vt" "t0"))).applyAll [.read "vb" "t" [], .write "w" [] (.value "vb") "w9"])
#guard derived back (is (hi (n "w")) 7) && derived back (atMost (hi (deref "r")) 8)
#guard !derived back (is (hi (n "w")) 1)
def whole (m : Nat) : St := iff 5 (acts [.write "t" [.field "secret"] (.value "one") "t5"]) id
  ((chainR m).applyAll [.readThrough "vt" "vr" [], .declare "t" "t" "vt" "t0"])
#guard (whole 0).WellFormed && (copy (chain 3 start) "hi").WellFormed && late.WellFormed
def wholeOnly : St := start.applyAll [.readThrough "vt" "vr" [], .declare "t" "t" "vt" "t0"]
#guard derived wholeOnly (atMost (hi (n "t")) 8)
#guard derived (wholeOnly.applyAll [.write "t" [.field "secret"] (.value "one") "t5"]) (atMost (hi (n "t")) 8)
#guard derived (whole 0) (atMost (hi (n "t")) 8)
#guard derived (whole 1) (atMost (hi (n "t")) 8)
#guard derived (whole 2) (atMost (hi (n "t")) 8)
#guard !derived (whole 2) (atMost (hi (n "t")) 7)

/-! Elements: the same behind a subscript, with the length and a range fact. -/
def among : St := (ite ((stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++ (Elements.names ++ flags).map (fun x => (x, u64, false))) Elements.known)).applyAll
    (small ++ Elements.names.map (fun x => (.read s!"v{x}" x [] : Act stSetting)) ++ [.lit "one" (u 1) u64]))
  (Elements.to "i") (Elements.to "j")).applyAll [.read "vr" "r" []]
def elem (i : Nat) (x f : String) : Act stSetting := .write "ws" [.index x, .field f] (.value "one") s!"ws{i}"
def elements : St := iff 3 (bump 3) id (iff 2 (acts [elem 2 "vd" "secret"]) id (iff 1 (acts [elem 1 "vi" "secret"]) id among))
#guard derived elements Elements.hiI && derived elements Elements.hiJ
#guard derived elements Elements.length
#guard derived elements (.rel (le (hi (deref "r")) (lit 8)))
#guard Elements.lost.all (!derived elements ·)
#guard !derived elements (.rel (le (hi (deref "r")) (lit 7)))
def rangeEntry (bounds : List Stated) : St :=
  (stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++
    ("i" :: flags).map (fun x => (x, u64, false)))
    (.rel (lt (n "i") (len (n "ws"))) :: bounds))).applyAll
      (small ++ [.read "vi" "i" [], .lit "one" (u 9) u64])

def ranged (m : Nat) : St :=
  (List.range m).foldl (fun st i => iff i (acts [elem i "vi" "lo"]) id st)
    (rangeEntry [Elements.every lo 5, Elements.every hi 5])
#guard derived (ranged 1) (Elements.every hi 5)
#guard !derived (ranged 1) (Elements.every hi 4)
#guard !derived (ranged 1) (Elements.every lo 5)
#guard (ranged 2).WellFormed && derived (ranged 2) (.rel (le (hi (at_ "ws" "i")) (lit 5)))
/-- The same conditional calls, with or without their carried
postconditions. Stopping at the read map retains the writes, result and
observations of the call. `bump` has no explicit postcondition. -/
def conditionalCalls (m : Nat) (entry : St) (ordered : Bool) : St :=
  (List.range m).foldl (fun st i =>
    let info := { call "bump" "p" "ri" .pair with result := s!"b{i}", site := s!"call{i}" }
    iff i (fun arm => if ordered then callContinuation stSetting arm info
      else (callReadMap stSetting arm info).1) id st)
    (entry.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none])

/-- With neither an entry bound on `lo` nor the postcondition `lo <= hi`,
the preserved high field cannot supply a bound on the low field. -/
def unorderedCalls : St := conditionalCalls 2 (rangeEntry [Elements.every hi 5]) false

#guard unorderedCalls.WellFormed && derived unorderedCalls (.rel (le (hi (at_ "ws" "i")) (lit 5)))
#guard derived unorderedCalls (Elements.every hi 5)
#guard !derived unorderedCalls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#guard !derived unorderedCalls (Elements.every lo 5)

/-- Even with the entry bound, a call can replace `lo`. The postcondition
must participate on the paths that took either call. -/
def unboundedWrites : St := conditionalCalls 2 (ranged 0) false

#guard unboundedWrites.WellFormed && !derived unboundedWrites (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#guard !derived unboundedWrites (Elements.every lo 5)

def calls : St := conditionalCalls 2 (ranged 0) true
#guard derived calls (.rel (le (hi (at_ "ws" "i")) (lit 5)))
#guard derived calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#guard !derived calls (.rel (le (lo (at_ "ws" "i")) (lit 4)))
#guard derived calls (Elements.every hi 5)
#guard !derived calls (Elements.every hi 4)
#guard !derived calls (Elements.every lo 4)
/-- One conditional call: `lo <= 5` at each element, from the entry's bounds and the type's
`lo <= hi` at the one the call may have written. After two, the derivation would have to try
which of the two conditions held, and nothing it reads asks for their truth values [DER-1]. -/
def callOnce : St := conditionalCalls 1 (ranged 0) true
#guard callOnce.WellFormed && derived callOnce (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#guard !derived callOnce (.rel (le (lo (at_ "ws" "i")) (lit 4)))
#guard derived callOnce (Elements.every lo 5)
#guard !derived callOnce (Elements.every lo 4)
#guard (let st := conditionalCalls 1 (ranged 0) false
        st.WellFormed && derived st (Elements.every hi 5) && !derived st (Elements.every lo 5))
#guard derived (ranged 2) (Elements.every hi 5)
#guard !derived (ranged 2) (Elements.every hi 4)
#guard derived (ranged 2) (.rel (le (hi (at_ "ws" "i")) (lit 5)))

/-- `if .. { set xs[0] = 1; }` `m` times: `xs[1]` is one value, the subscripts being literals
[STATE-3], and keeps what is known of it. -/
def literals (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [.write "xs" [.index "zero"] (.value "one") s!"xs{i}"]) id st)
  ((stateAtEntry stSetting (sig ([("xs", .arr u64, false), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (len (n "xs")) 4, is (.index (n "xs") (lit 1)) 5, is (.index (n "xs") (lit 0)) 5])).applyAll (small ++ [.lit "zero" (u 0) u64, .lit "one" (u 1) u64]))
-- Only a literal offset separates the two reads before the problem is
-- formed. The requirement m == 0 separates them in the derivation.
def indexedAgain (index : String) : St :=
  (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("m", u64, false)]
    [is (len (n "xs")) 4, is (n "m") 0, is (.index (n "xs") (lit 1)) 5])).applyAll
    [.lit "zero" (u 0) u64, .lit "one" (u 1) u64, .read "vm" "m" [],
     .read "before" "xs" [.index "one"], .write "xs" [.index index] (.value "one") "afterWrite",
     .read "after" "xs" [.index "one"]]
#guard (indexedAgain "zero").WellFormed && (indexedAgain "zero").oneValue 9 "before" "after"
#guard !(indexedAgain "vm").oneValue 9 "before" "after" &&
  derived (indexedAgain "vm") (is (.index (n "xs") (lit 1)) 5)
#guard (indexedAgain "one").WellFormed && !(indexedAgain "one").oneValue 9 "before" "after" &&
  !derived (indexedAgain "one") (is (.index (n "xs") (lit 1)) 5)
#guard derived (literals 1) (is (.index (n "xs") (lit 1)) 5)
#guard derived (literals 2) (is (len (n "xs")) 4)
#guard derived (literals 2) (is (.index (n "xs") (lit 1)) 5)
#guard !derived (literals 2) (is (.index (n "xs") (lit 0)) 5)

/-! A variant's field, and a parameter's referent. -/
def variants : St := (List.range 3).foldl (fun st i => iff i (acts [.write "e" [.payload "Branch" "t"] (.value "one") s!"e{i}"]) id st)
  ((stateAtEntry stSetting (sig ([("e", .insn, false), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [Payloads.branch (n "e"), is (Payloads.bt (n "e")) 3, is (Payloads.bc (n "e")) 4])).applyAll (small ++ [.lit "one" (u 1) u64]))
#guard derived variants (Payloads.branch (n "e"))
#guard derived variants (is (Payloads.bc (n "e")) 4)
#guard !derived variants (is (Payloads.bt (n "e")) 3)
def referent : St := (List.range 3).foldl (fun st i => iff i (fun st => callContinuation stSetting st
    { call "bump" "p" "vp" .pair with result := s!"b{i}", site := s!"call{i}" }) id st)
  ((stateAtEntry stSetting { sig ([("p", .ref .pair, true), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (lo (deref "p")) 6, is (hi (deref "p")) 7] with fn := "bump" }).applyAll (small ++ [.read "vp" "p" []]))
#guard derived referent (is (hi (deref "p")) 7)
#guard !derived referent (is (lo (deref "p")) 6)

end Chains

/-! ## Range clauses after several branches beside what they read

Each `if` has a condition of its own and writes 9 to one field at `i`. A clause that
reads only other parts is one relation throughout [STATE-3, STATE-4], and DER-1
proves it for new values of its variables. After each loop the clause holds of
what its body leaves alone [STATE-5]. -/

namespace Ranges

open Chains (flags iff acts)

/-- The parameters of this group and `reqs`, `i < ws.len`, `i < v.len` and `i < ops.len`. -/
def base (reqs : List Stated) : St := (stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("us", .arr .pair, false), ("v", .arr u64, false),
    ("g", .arr (.arr .pair), false), ("ops", .arr .insn, false), ("m", u64, false), ("i", u64, false), ("j", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    ([.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "i") (len (n "v"))), .rel (lt (n "i") (len (n "ops")))] ++ reqs))).applyAll
  (small ++ [.read "vi" "i" [], .read "vj" "j" [], .lit "one" (u 9) u64])
/-- `m` times `if .. { set x[i].f = 9; }`. -/
def times (m : Nat) (x : String) (path : List SStep) (st : St) (from_ : Nat := 0) : St :=
  ((List.range m).map (· + from_)).foldl (fun st i => iff i (acts [.write x path (.value "one") s!"{x}{i}"]) id st) st
def beside (m : Nat) (st : St) (from_ : Nat := 0) : St := times m "ws" [.index "vi", .field "lo"] st from_
def two (concl : List Rel) (guards : List Rel) (a b : Term) : Stated :=
  .range { name := "two", guards, concl, binders := [{ var := "x", lo := lit 0, hi := a }, { var := "y", lo := lit 0, hi := b }] }
def h (x : Term) : Term := hi (.index (n "ws") x)
def l (x : Term) : Term := lo (.index (n "ws") x)
def eachW (c : Rel) (gs : List Rel := []) : Stated := all "k" (len (n "ws")) c gs

/-! Two variables. -/
def sorted (f : Term → Term) (op : Cmp := .le) : Stated :=
  two [.cmp op (f (n "x")) (f (n "y"))] [lt (n "x") (n "y")] (len (n "ws")) (len (n "ws"))
#guard derived (beside 1 (base [sorted h])) (sorted h)
#guard derived (beside 2 (base [sorted h])) (sorted h)
#guard derived (beside 4 (base [sorted h])) (sorted h)
#guard !derived (beside 2 (base [sorted h])) (sorted h .lt)
#guard !derived (beside 2 (base [sorted l])) (sorted l)
#guard derived (beside 2 (base [sorted h .ne])) (sorted h .ne)
#guard derived (beside 2 (base [sorted h, .rel (lt (n "j") (n "i"))])) (.rel (le (h (n "j")) (h (n "i"))))

/-! A read whose subscript is a read: `hi` is its own inverse. -/
def inside : Stated := eachW (lt (h (n "k")) (len (n "ws")))
def inverse : Stated := eachW (eq (h (h (n "k"))) (n "k"))
def back (op : Cmp := .eq) : Stated := .rel (.cmp op (h (h (n "i"))) (n "i"))
#guard !derived (beside 2 (base [inside])) inverse
/-- Two elements with one `hi` are one element. -/
def distinct : Stated := two [.cmp .ne (h (n "x")) (h (n "y"))] [.cmp .ne (n "x") (n "y")] (len (n "ws")) (len (n "ws"))
-- `hi` is one to one where it is its own inverse, as before the branches.
#guard derived (beside 2 (base [inside, inverse])) distinct
#guard !derived (beside 2 (base [inside])) distinct
def owed (t : Term) : Obligation := .scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := len (n "ws") }] t
-- Each `hi` is a subscript, so its read under a binder is defined.
#guard ObligationProblem.derives (beside 2 (base [inside])) (owed (h (h (n "k"))))
#guard !ObligationProblem.derives (beside 2 (base [])) (owed (h (h (n "k"))))

/-! Reads in guards. -/
def ifLo (z : Int) : Stated := eachW (le (h (n "k")) (lit 5)) [le (l (n "k")) (lit z)]
def secret (m : Nat) (st : St) : St := times m "ws" [.index "vi", .field "secret"] st
-- A guard that reads a field, once a branch wrote beside it, or wrote it a value that only narrows the guard (#2093).
#guard derived (secret 1 (base [ifLo 3])) (ifLo 3)
#guard !derived (secret 3 (base [ifLo 3])) (ifLo 4)
-- A changed guard: `lo` is 9 at `i`, so the clause still holds there.
#guard derived (beside 1 (base [ifLo 3])) (ifLo 3)
#guard !derived (beside 1 (base [ifLo 3])) (ifLo 9)
def nine (st : St) : St := st.applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "wsx"]
#guard derived (nine (base [ifLo 3])) (ifLo 3)
#guard !derived (nine (base [ifLo 3])) (ifLo 9)
def ifHigh : Stated := eachW (le (h (n "k")) (lit 5)) [ge (l (n "k")) (lit 4)]
#guard !derived (beside 2 (base [ifHigh])) ifHigh
def except (f : Term → Term) (z : Int) : Stated := eachW (le (f (n "k")) (lit z)) [.cmp .ne (n "k") (n "i")]
#guard derived (beside 1 (base [eachW (le (l (n "k")) (lit 5))])) (except l 5)
#guard !derived (beside 2 (base [eachW (le (l (n "k")) (lit 5))])) (except l 4)
#guard !derived (beside 2 (base [eachW (le (l (n "k")) (lit 5))])) (eachW (le (l (n "k")) (lit 5)))
#guard derived (beside 2 (base [Elements.every lo 9])) (Elements.every lo 9)

/-! The field changed once, and steps beside it. -/
def hiOnce (st : St) : St := iff 6 (acts [.write "ws" [.index "vi", .field "hi"] (.value "one") "h6"]) id st
def bound : Stated := Elements.every hi 5
#guard derived (beside 2 (hiOnce (base [bound]))) (except h 5)
#guard derived (beside 2 (hiOnce (base [bound]))) (Elements.every hi 9)
#guard !derived (beside 2 (hiOnce (base [bound]))) bound
#guard !derived (hiOnce (beside 2 (base [bound]))) bound
#guard !derived ((beside 2 (base [bound])).applyAll [.read "vj0" "us" [.index "vi"], .write "ws" [.index "vi"] (.value "vj0") "e6"]) bound
#guard derived (hiOnce (beside 1 (base [bound]))) (except h 5)

/-! Loops. -/
def loop' (name : String) (f : String) (invs : List Stated) (st : St) : St := header stSetting (fun _ _ => true) st
  { name, writes := [("ws", { path := [.index "*", .field f] })],
    invariants := invs.map fun s => match s with | .range c => .range c | .rel r => .rel "r" r }
#guard derived (loop' "L" "lo" [] (beside 2 (base [bound]))) bound
#guard derived (beside 2 (loop' "L" "lo" [] (beside 1 (base [bound]))) 3) bound
#guard !derived (beside 2 (loop' "L" "hi" [] (beside 1 (base [bound]))) 3) bound
#guard derived (beside 2 (loop' "L" "hi" [Elements.every hi 7] (beside 1 (base [bound]))) 3) (Elements.every hi 7)
#guard !derived (beside 2 (loop' "L" "hi" [Elements.every hi 7] (beside 1 (base [bound]))) 3) bound
#guard derived (loop' "L" "lo" [] (beside 2 (base [sorted h]))) (sorted h)

/-! Copies. -/
def hU (x : String) (z : Int) : Stated := all "k" (len (n x)) (le (hi (at_ x "k")) (lit z))
def copyOf (x y : String) (st : St) : St := st.applyAll [.read s!"v{x}'" x [], .declare y y s!"v{x}'" s!"{y}0"]
#guard derived (copyOf "ws" "t" (beside 2 (base [bound]))) (hU "t" 5)
#guard derived (times 2 "t" [.index "vi", .field "lo"] (copyOf "ws" "t" (beside 1 (base [bound]))) 3) (hU "t" 5)
#guard !derived (times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (beside 1 (base [bound]))) 3) (hU "t" 5)
#guard derived (times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (beside 1 (base [bound]))) 3) bound
/-- `t` is a copy of `ws`, and either subscript or read may be of the other. -/
def mixed (a b : String) : Stated := all "k" (len (n "ws")) (eq (hi (.index (n a) (hi (at_ b "k")))) (n "k"))
#guard derived (copyOf "ws" "t" (base [inside, inverse])) (mixed "t" "ws")
#guard derived (copyOf "ws" "t" (base [inside, inverse])) (mixed "ws" "t")
#guard derived (copyOf "ws" "t" (base [inside, inverse])) (.rel (eq (hi (.index (n "t") (hi (at_ "t" "i")))) (n "i")))
#guard !derived (copyOf "ws" "t" (beside 2 (base [inside]))) (mixed "t" "t")
/-- `t` is `ws` with one `hi` changed: a clause with reads of both. -/
def pair_ (op : Cmp) : Stated := all "k" (len (n "ws")) (.cmp op (hi (at_ "ws" "k")) (hi (at_ "t" "k")))
def lowerCopy : St := times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (base [bound]))
#guard derived lowerCopy (pair_ .le)
#guard !derived lowerCopy (pair_ .eq)
#guard derived (times 2 "t" [.index "vi", .field "lo"] (copyOf "ws" "t" (beside 2 (base []))) 3) (pair_ .eq)

/-! An element below a row, and a copied row. -/
def cellHi (z : Int) : Stated :=
  .range { name := "cells", guards := [], concl := [le (hi (.index (at_ "g" "x") (n "y"))) (lit z)], binders := [{ var := "x", lo := lit 0, hi := len (n "g") }, { var := "y", lo := lit 0, hi := len (at_ "g" "x") }] }
def inG : List Stated := [.rel (lt (n "i") (len (n "g"))), .rel (lt (n "j") (len (at_ "g" "i"))), cellHi 5]
def grid (m : Nat) : St := times m "g" [.index "vi", .index "vj", .field "lo"] (base inG)
#guard derived (grid 1) (cellHi 5)
#guard derived (grid 2) (cellHi 5)
#guard !derived (grid 2) (cellHi 4)
def rowOf (m : Nat) : St := (grid m).applyAll [.read "vrow" "g" [.index "vi"], .declare "t" "t" "vrow" "t0"]
-- `let t = g[i];` holds what the clause over `g` says of its row.
#guard derived (rowOf 0) (hU "t" 5)
#guard !derived (rowOf 0) (hU "t" 4)
#guard derived (rowOf 2) (hU "t" 5)
#guard derived (rowOf 1) (hU "t" 5)
#guard !derived (rowOf 1) (hU "t" 4)
#guard !derived (rowOf 2) (hU "t" 4)

/-! A variant's field. -/
def pays (z : Int) : Stated := all "k" (len (n "ops")) (le (Payloads.bc (at_ "ops" "k")) (lit z)) [.isV (at_ "ops" "k") false "Branch"]
def paid (m : Nat) (f : String) : St := times m "ops" [.index "vi", .payload "Branch" f] (base [pays 5, Payloads.branch (at_ "ops" "i")])
#guard derived (paid 2 "t") (pays 5)
#guard !derived (paid 2 "t") (pays 4)
#guard !derived (paid 2 "c") (pays 5)
#guard derived (paid 2 "c") (pays 9)

/-! Through a choice of two arrays, and through a parameter. -/
def to' (x : String) : List (Act stSetting) := [.form s!"r{x}" x [] (.ref (.arr .pair)) none, .declare "r" "r" s!"r{x}" s!"r at {x}"]
def either (reqs : List Stated) : St := (ite (base reqs) (to' "ws") (to' "us")).applyAll [.read "vr" "r" []]
def viaR (z : Int) : Stated := all "k" (len (deref "r")) (le (hi (.index (deref "r") (n "k"))) (lit z))
#guard derived (either [bound, hU "us" 5]) (viaR 5)
#guard !derived (beside 2 (either [bound, hU "us" 6])) (viaR 5)
def param (m : Nat) (step : Nat → St → St) : St := (List.range m).foldl (fun st i => iff i (step i) id st)
  ((stateAtEntry stSetting { sig ([("q", .ref (.arr .pair), true), ("m", u64, false), ("i", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [.rel (lt (n "i") (len (deref "q"))), Forwarded.every hi 5] with fn := "setSecond" }).applyAll
   (small ++ [.read "vi" "i" [], .lit "one" (u 9) u64, .form "re" "q^" [.index "vi"] (.ref .pair) none]))
def pw (i : Nat) (st : St) : St := st.applyAll [.write "q^" [.index "vi", .field "lo"] (.value "one") s!"q{i}"]
def same (f : Term → Term) : Stated := all "a" (len (deref "q")) (eq (f (Forwarded.item "a")) (.entry (f (Forwarded.item "a"))))
#guard derived (param 1 pw) (Forwarded.every hi 5)
#guard derived (param 2 pw) (Forwarded.every hi 5)
#guard derived (param 2 pw) (same hi)
#guard !derived (param 2 pw) (same lo)

/-! Reads that name no binder beside one that does. -/
def least : Stated := eachW (le (h (n "i")) (h (n "k")))
#guard derived (beside 1 (base [least])) least
#guard derived (beside 2 (base [least])) least
#guard !derived (beside 2 (base [least])) (eachW (lt (h (n "i")) (h (n "k"))))
def least0 : Stated := eachW (le (h (lit 0)) (h (n "k")))
#guard derived (beside 2 (base [least0])) least0
#guard derived (beside 2 (base [least0])) (.rel (le (h (lit 0)) (h (n "i"))))
#guard !derived (beside 2 (base [least0])) (.rel (lt (h (lit 0)) (h (n "i"))))
def rel2 (op : Cmp) : Stated := eachW (.cmp op (l (n "k")) (h (n "k")))
#guard !derived (beside 2 (base [rel2 .lt])) (rel2 .lt)
#guard derived (secret 2 (base [rel2 .lt])) (rel2 .lt)
def shifted (op : Cmp := .le) : Stated := eachW (.cmp op (h (n "k")) (h (.add (n "k") (lit 1)))) [lt (.add (n "k") (lit 1)) (len (n "ws"))]
#guard !derived (beside 2 (base [shifted])) (shifted .lt)
-- No write changes an `hi`, so the clause still holds.
#guard derived (beside 1 (base [shifted])) shifted

/-! Without a step the same clauses are derived, and through the chosen array after one. -/
#guard derived (base [inside, inverse]) (back)
#guard ObligationProblem.derives (base [inside]) (owed (h (h (n "k"))))
#guard derived (base [ifLo 3]) (ifLo 3)
#guard derived (base [shifted]) shifted
def viaRi (z : Int) : Stated := .rel (le (hi (.index (deref "r") (n "i"))) (lit z))
def eitherI (z : Int) : St := either [bound, hU "us" z, .rel (lt (n "i") (len (n "us")))]
#guard derived (beside 1 (eitherI 6)) (viaR 6)
def thru (m : Nat) (st : St) : St := (List.range m).foldl (fun st i => iff i (acts [.through "vr" [.index "vi", .field "lo"] (.value "one") s!"g{i}"]) id st) st
#guard derived (thru 2 (eitherI 5)) bound
#guard derived (thru 2 (eitherI 5)) (viaR 5)
#guard !derived (thru 2 (eitherI 5)) (viaR 4)
#guard !derived (thru 2 (eitherI 5)) (viaRi 4)
#guard derived ((eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0"]) (viaR 5)
#guard derived (loop' "L" "lo" [] (eitherI 5)) (viaR 5)
#guard derived ((eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0",
  .through "vr" [.index "vi", .field "lo"] (.value "one") "g1"]) (viaR 5)
#guard derived (beside 2 (either [bound, hU "us" 5])) (viaR 5)
#guard derived (beside 2 (either [bound, hU "us" 6])) (viaR 6)
#guard derived (secret 2 (either [bound, hU "us" 5])) (viaR 5)
#guard derived (thru 1 (eitherI 5)) (viaR 5)

#guard derived (beside 2 (base [shifted])) shifted
#guard derived (beside 2 (base [eachW (le (l (n "k")) (lit 5))])) (except l 5)
#guard derived (hiOnce (beside 2 (base [bound]))) (except h 5)
#guard derived (beside 2 (base [inside, inverse])) inverse
#guard derived (beside 2 (base [inside, inverse])) back
#guard derived (copyOf "ws" "t" (beside 2 (base [inside, inverse]))) (mixed "t" "t")
#guard derived (copyOf "ws" "t" (beside 2 (base [inside, inverse]))) (.rel (eq (hi (.index (n "t") (hi (at_ "t" "i")))) (n "i")))
#guard derived (thru 2 (eitherI 5)) (viaRi 5)
#guard formedRefusal (beside 2 (base [inside])) back
#guard formedRefusal (copyOf "ws" "t" (beside 2 (base [inside]))) (.rel (eq (hi (.index (n "t") (hi (at_ "t" "i")))) (n "i")))
#guard derived (beside 1 (base [inside, inverse])) inverse
#guard derived (beside 1 (base [inside, inverse])) back
#guard derived (copyOf "ws" "t" (beside 1 (base [inside, inverse]))) (mixed "t" "t")
#guard derived (copyOf "ws" "t" (beside 1 (base [inside, inverse]))) (.rel (eq (hi (.index (n "t") (hi (at_ "t" "i")))) (n "i")))
end Ranges

end KeptFactsCornersTesting
