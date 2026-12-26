import Fixtures.KeptFactsTesting

/-!
# What writes and calls leave known, in combination (#2071)

`KeptFactsTesting.lean` takes each form by itself. Here a reference of several
targets leads to elements, its arms change the container before they form it,
calls nest and repeat, and range clauses read through a reference parameter in
the forms a program writes. What each obligation should be is read from the
draft specification alone: STATE-3 gives each target's root its new version
under the condition that selects the target, and keeps every place disjoint
from the changed one; STATE-5 does so at a header; REL-4 says where a read is
defined; DER-1 derives. Beside each obligation that follows is a near one that
is false at some arrival.
-/

namespace KeptFactsCornersTesting

open Kernel RelProbe StateProbe
def timed (name : String) (f : Unit → Bool) : IO Unit := do
  let a ← IO.monoMsNow
  let r ← if f () then pure "true" else pure "FALSE"
  let b ← IO.monoMsNow
  if b - a > 400 || r == "FALSE" then IO.println s!"T {name} {r} {b - a} ms"
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open KeptFactsTesting (defined call)

def is (t : Term) (z : Int) : Stated := .rel (eq t (lit z))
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
#eval timed "50" (fun _ => decide (derived st (.rel (le (hi (deref "r")) (lit 8)))))
def hiI : Stated := is (hi (at_ "ws" "i")) 7
def hiJ : Stated := is (hi (at_ "ws" "j")) 8
def loK : Stated := is (lo (at_ "ws" "k")) 6
def length : Stated := is (len (n "ws")) 9
def loI : Stated := is (lo (at_ "ws" "i")) 6
def loJ : Stated := is (lo (at_ "ws" "j")) 6
def kept : List Stated := [hiI, hiJ, loK, length]
def lost : List Stated := [loI, loJ]
#eval timed "61" (fun _ => decide (derived (bump st) hiJ))
#eval timed "64" (fun _ => decide (!derived (bump st) loI))
#eval timed "67" (fun _ => decide (derived (bump st) (.rel (le (hi (deref "r")) (lit 8)))))
/-- The same call again. -/
def twice : St := callContinuation stSetting (bump st) (again (call "bump" "p" "vr" .pair))
#eval timed "72" (fun _ => decide (lost.all (!derived twice ·)))

/-- On the edge where `m >= 10` the call changed `ws[j]` alone. -/
def edge (on : Bool) : St := (bump st).applyAll [.branch "small" on "later"]
#eval timed "78" (fun _ => decide (derived (edge true) loJ))

/-- `set r^.lo = 1;`. -/
def written : St := st.applyAll [.through "vr" [.field "lo"] (.value "one") "wsw"]
#eval timed "84" (fun _ => decide (derived written hiJ))
#eval timed "87" (fun _ => decide (!derived written loI))
#eval timed "90" (fun _ => decide (derived written (is (lo (deref "r")) 1)))
-- and a call after it.
#eval timed "94" (fun _ => decide (derived (bump written) hiI))

/-! Each arm changes `ws` before it forms its reference, so the two targets are
formed in two versions. -/

def set_ (x v ver : String) : Act stSetting := .write "ws" [.index x, .field "hi"] (.value v) ver
/-- `if m < 10 { set ws[d].hi = 1; r = &ws[i]; } else { r = &ws[j]; }`. -/
def oneArm : St := choice [set_ "vd" "one" "ws1"] []
/-- `let c = r^.lo;`. -/
def copied : St := oneArm.applyAll [.readThrough "vc" "vr" [.field "lo"], .declare "c" "c" "vc" "c0"]
#eval timed "106" (fun _ => decide (!derived copied (.rel (le (n "c") (lit 5)))))
#eval timed "109" (fun _ => decide (derived (bump oneArm) loK))
#eval timed "112" (fun _ => decide (!derived (bump oneArm) loJ))
/-- `if m < 10 { set ws[d].hi = 1; r = &ws[i]; } else { set ws[d].hi = 2; r = &ws[j]; }`. -/
def bothArms : St := choice [set_ "vd" "one" "ws1"] [set_ "vd" "two" "ws2"]
#eval timed "117" (fun _ => decide (derived (bump bothArms) loK))

/-- `if m < 10 { bump(p: &ws[i]); }`, then `bump(p: &ws[j]);`, both formed before. -/
def inArm : St :=
  let fork := fork.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none, .form "rj" "ws" [.index "vj"] (.ref .pair) none]
  let st := join stSetting "J" fork
    [callContinuation stSetting (fork.applyAll [.branch "small" true "then"]) (call "bump" "p" "ri" .pair),
     fork.applyAll [.branch "small" false "else"]]
  callContinuation stSetting st (again (call "bump" "p" "rj" .pair))
#eval timed "128" (fun _ => decide ([hiI, loK].all (derived inArm)))

/-- A loop that calls `bump(p: r)`, `r` chosen before it: a call in its body. -/
def loop : St := bump (header stSetting (fun _ _ => false) st { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })] })
#eval timed "134" (fun _ => decide (derived loop hiJ))
#eval timed "137" (fun _ => decide (lost.all (!derived loop ·)))

/-! ### Range facts over what a call leaves -/

def every (f : Term → Term) (z : Int) (guards : List Rel := []) : Stated :=
  all "a" (len (n "ws")) (le (f (at_ "ws" "a")) (lit z)) guards
def ranged : St := (stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))), every lo 5, every hi 5])).applyAll
  (small ++ [.read "vi" "i" [], .read "vj" "j" []])
def one : St := callContinuation stSetting (ranged.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none]) (call "bump" "p" "ri" .pair)
def other (x : String) : Rel := .cmp .ne (n "a") (n x)
#eval timed "150" (fun _ => decide (!derived one (every lo 5)))
def either : St := bump ((ite ranged (to "i") (to "j")).applyAll [.read "vr" "r" []])
#eval timed "154" (fun _ => decide (derived either (every hi 5)))
#eval timed "157" (fun _ => decide (derived either (every lo 5 [other "i", other "j"])))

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
#eval timed "173" (fun _ => decide (derived ticked loK))
#eval timed "176" (fun _ => decide (!derived ticked loI))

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
#eval timed "195" (fun _ => decide (derived two loK))
#eval timed "198" (fun _ => decide (!derived two loJ))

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
/-- `set w.lo = 1;` after the choice, and `set w.hi = 1;` in the first arm. -/
def direct : St := plain.applyAll [set_ "w" "lo" "one" "w1"]
def oneArm : St := pick [set_ "w" "hi" "one" "w1"] []
#eval timed "235" (fun _ => decide (reads oneArm 6 8 && copies oneArm 6 8 && tight oneArm 6 8))

/-- `set r^.secret = 1;`. -/
def beside : St := plain.applyAll [.through "vr" [.field "secret"] (.value "one") "g1"]
#eval timed "241" (fun _ => decide (tight beside 6 8))
/-- `set r^.lo = 1;`. -/
def written : St := plain.applyAll [.through "vr" [.field "lo"] (.value "one") "g1"]
#eval timed "246" (fun _ => decide (derived (copy written "lo") (atMost (n "c") 1)))
/-- `bump(p: r);`. -/
def called : St := callContinuation stSetting plain (call "bump" "p" "vr" .pair)
#eval timed "251" (fun _ => decide (derived (copy called "hi") (atMost (n "c") 8)))

/-- Each arm writes the root it chooses, or the other one. -/
def ownRoots : St := pick [set_ "w" "hi" "one" "w1"] [set_ "z" "hi" "two" "z1"]
#eval timed "257" (fun _ => decide (reads ownRoots 6 2))
def otherRoots : St := pick [set_ "z" "hi" "one" "z1"] [set_ "w" "hi" "two" "w1"]
#eval timed "261" (fun _ => decide (reads otherRoots 6 8))

/-- `set r^.lo = 1; if m < 10 { .. }`: in the arm `r` leads to `w`. -/
def edge : St := written.applyAll [.branch "small" true "later"]
#eval timed "267" (fun _ => decide (derived edge (is (lo (n "z")) 6)))
#eval timed "270" (fun _ => decide (!derived edge (atMost (hi (deref "r")) 6)))

/-- `bump(p: r);` where the arm that forms a target wrote a sibling field of it. -/
def armCall (x : String) : St := callContinuation stSetting (pick [set_ x "secret" "one" "g1"] []) (call "bump" "p" "vr" .pair)
#eval timed "276" (fun _ => decide (derived (armCall "w") (is (hi (n "z")) 8) && derived (armCall "z") (is (hi (n "w")) 7)))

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
#eval timed "299" (fun _ => decide (derived st (.rel (le (hi (deref "r")) (lit 9)))))
def called : St := callContinuation stSetting st (call "bump" "p" "vr" .pair)
#eval timed "303" (fun _ => decide (["a", "b", "e"].all fun x => !derived called (is (lo (n x)) 6)))

end Nested

/-! ## An element of an element

`r = &rows[a][b]`, `a != d`, `b != c`. -/

namespace Rows

def cell (x y : String) : Term := .index (at_ "rows" x) (n y)
def before : St := (stateAtEntry stSetting (sig [("rows", .arr (.arr u64), false), ("w", .arr u64, false), ("a", u64, false),
      ("b", u64, false), ("c", u64, false), ("d", u64, false)]
    [.rel (lt (n "a") (len (n "rows"))), .rel (lt (n "d") (len (n "rows"))), .rel (lt (n "b") (len (at_ "rows" "a"))),
     .rel (lt (n "c") (len (at_ "rows" "a"))), .rel (lt (n "b") (len (at_ "rows" "d"))), .rel (.cmp .ne (n "a") (n "d")),
     .rel (.cmp .ne (n "b") (n "c")), is (cell "a" "b") 5, is (cell "a" "c") 6, is (cell "d" "b") 7, is (len (n "rows")) 8,
     is (len (at_ "rows" "a")) 9])).applyAll
  [.read "va" "a" [], .read "vb" "b" [], .read "vd" "d" [], .read "vw" "w" [], .lit "one" (u 1) u64,
   .form "re" "rows" [.index "va", .index "vb"] (.ref u64) none]
def set (st : St) : St := callContinuation stSetting st (call "setSecond" "q" "re" u64)
#eval timed "325" (fun _ => decide (derived (set before) (is (len (n "rows")) 8)))
/-- `set rows[d][b] = 1;` between. -/
def cellSet : St := before.applyAll [.write "rows" [.index "vd", .index "vb"] (.value "one") "rows1"]
#eval timed "330" (fun _ => decide (derived (set cellSet) (is (cell "a" "c") 6)))
/-- `set rows[d] = w;` between: another row, so `r` still leads to `rows[a][b]`.
That `a` and `d` differ is derived, and where a path leads is found from the
versions' places alone (`leadsPast`), so the places after it are not kept. -/
def rowSet : St := before.applyAll [.write "rows" [.index "vd"] (.value "vw") "rows1"]
#eval timed "337" (fun _ => decide (derived rowSet (is (cell "a" "c") 6)))
#eval timed "340" (fun _ => decide (limit (set rowSet) (is (len (at_ "rows" "a")) 9)))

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
#eval timed "358" (fun _ => decide ([once, twice].all fun st => derived st (is (bc (n "e")) 4)))

/-- `let r = if m < 10 { &e } else { &g };`, both holding `Branch`. -/
def choice (g : String) : St := (ite ((stateAtEntry stSetting (sig [("e", .insn, false), ("g", .insn, false), ("m", u64, false)]
    [branch (n "e"), .rel (.isV (n "g") false g), .rel (le (bc (n "e")) (lit 3)), .rel (le (bc (n "g")) (lit 4))])).applyAll small)
  [.form "ra" "e" [] (.ref .insn) none, .declare "r" "r" "ra" "r1"]
  [.form "rb" "g" [] (.ref .insn) none, .declare "r" "r" "rb" "r2"])
#eval timed "367" (fun _ => decide (derived (choice "Branch") (.rel (le (bc (deref "r")) (lit 4)))))

/-- `ops: &Array<Insn>`: a field of the variant an element holds. -/
def item (x : String) : Term := .index (deref "ops") (n x)
def ops (reqs : List Stated) : St :=
  stateAtEntry stSetting (sig [("ops", .ref (.arr .insn), true), ("i", u64, false), ("v", .ref .insn, true)] reqs)
def bound : Stated := .rel (lt (n "i") (len (deref "ops")))
#eval timed "376" (fun _ => decide (defined (ops [bound, branch (item "i")]) (bc (item "i"))))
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
#eval timed "401" (fun _ => decide ((follows false).all fun x => derived (array false x.1) x.2))
#eval timed "404" (fun _ => decide ((follows true)[2]?.any fun x => derived (array true x.1) x.2))
#eval timed "407" (fun _ => decide ((follows true)[5]?.any fun x => derived (array true x.1) x.2))

/-- `match v^ { .. }`, whose arm says which variant `v^` holds. -/
def matched (reqs : List Stated) (arm : Nat) : St := (ops reqs).applyAll
  [.read "rv" "v" [], .readThrough "vv" "rv" [], .arm "vv" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
def notHalt : Stated := .rel (.isV (deref "v") true "Halt")
#eval timed "416" (fun _ => decide (defined (matched [notHalt] 1) (bc (deref "v")) && derived (matched [notHalt] 1) (.rel (ge (bc (deref "v")) (lit 0)))))
/-- The same where only the function's effect row, `reads(v)`, names `v^` [STATE-6]. -/
def reading : StateSetting := { stSetting with rowPaths := fun _ x => if x == "v" then [{ path := [] }] else [] }
def armOf (arm : Nat) : State reading := (stateAtEntry reading
    { fn := "f", params := [("v", T.ref .insn, true)], ctx := {}
      contract := { params := ["v"], result := "result", requires := [], ensures := [] } }).applyAll
  [.read "rv" "v" [], .readThrough "vv" "rv" [], .arm "vv" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
#eval timed "425" (fun _ => decide (defined (armOf 1) (bc (deref "v"))))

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
#eval timed "445" (fun _ => decide (derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back)))
-- `2 * k` takes no odd value, so `v[2 * k]` for each `k` is no `v[m]` for each `m` (`moveOf`).
#eval timed "449" (fun _ => decide (limit (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 2)))
#eval timed "452" (fun _ => decide (derived (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift)))
-- `v[k + i - 1]` for each `k` in `lo..hi`.
def before (lo hi : Int) : Stated :=
  .range { name := "before", guards := [], concl := [ge (.index (deref "v") (.sub (.add (n "k") (n "i")) (lit 1))) (lit 0)],
           binders := [{ var := "k", lo := lit lo, hi := lit hi }] }
#eval timed "459" (fun _ => decide (!derived (on (.arr u64) [room (deref "v")]) (before 0 5)))

/-- `forall k in 0..v^.len when k + 1 < v^.len: v^[k] <= v^[k + 1]`. -/
def adjacent (op : Cmp := .le) : Stated :=
  all "k" (len (deref "v")) (.cmp op (.index (deref "v") (n "k")) (.index (deref "v") (.add (n "k") (lit 1))))
    [lt (.add (n "k") (lit 1)) (len (deref "v"))]
#eval timed "467" (fun _ => decide (!derived (on (.arr u64) [adjacent]) (adjacent .lt)))

/-- `forall k in 0..v^.len: v^[k].lo <= v^[k].hi`. -/
def ordered (op : Cmp := .le) : Stated :=
  all "k" (len (deref "v")) (.cmp op (lo (.index (deref "v") (n "k"))) (hi (.index (deref "v") (n "k"))))

/-- `forall x in 0..v^.len, y in 0..v^[x].len: v^[x][y] <= z`. -/
def cells (z : Int) : Stated :=
  let row := Term.index (deref "v") (n "x")
  .range { name := "cells", guards := [], concl := [le (.index row (n "y")) (lit z)],
           binders := [{ var := "x", lo := lit 0, hi := len (deref "v") }, { var := "y", lo := lit 0, hi := len row }] }
#eval timed "480" (fun _ => decide (derived (on (.arr (.arr u64)) [cells 5]) (cells 5)))

/-- `forall x in 0..4, y in 0..4 when x != y: v[x] != v[y]`, or another
comparison of the two. -/
def pairs (v : Term) (op : Cmp := .ne) (guards : List Rel := [.cmp .ne (n "x") (n "y")]) : Stated :=
  .range { name := "pairs", guards, concl := [.cmp op (.index v (n "x")) (.index v (n "y"))],
           binders := [{ var := "x", lo := lit 0, hi := lit 4 }, { var := "y", lo := lit 0, hi := lit 4 }] }
#eval timed "489" (fun _ => decide (derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v"))))
#eval timed "492" (fun _ => decide (!derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v") .eq)))

/-- `forall k in 0..v^.len: v^[k] <= p^[k]`, with `v^.len <= p^.len`. -/
def under (op : Cmp := .le) : Stated := all "k" (len (deref "v")) (.cmp op (.index (deref "v") (n "k")) (.index (deref "p") (n "k")))
def shorter : Stated := .rel (le (len (deref "v")) (len (deref "p")))
#eval timed "499" (fun _ => decide (derived (on (.arr u64) [shorter, under]) (under)))

/-- The definedness of a read under a binder, asked by itself. -/
def definedUnder (st : St) (top : Term) (t : Term) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := top }] t)
#eval timed "506" (fun _ => decide (!definedUnder (on (.arr .pair) []) (.add (len (deref "v")) (lit 1)) (lo (.index (deref "v") (n "k")))))

/-- `v^[i] <= z` from what a clause says of every element below a bound: the
clause reads each of them, `v^[i]` among them [STATE-6]. -/
def chosen (z : Int) : Stated := .rel (le (.index (deref "v") (n "i")) (lit z))
def first (z : Int) : Stated := all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit z))
#eval timed "514" (fun _ => decide (!derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (chosen 4)))
-- A clause that reads one element says nothing of another.

/-- `let r = if m < 10 { &xs } else { &ys };`, each element at most 5, and
`let t = if m < 10 { xs } else { ys };`. -/
def upto (x : Term) (z : Int) : Stated := all "k" (len x) (le (.index x (n "k")) (lit z))
def arrays : St := (ite ((stateAtEntry stSetting (sig [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)]
    [upto (n "xs") 5, upto (n "ys") 5, four (n "xs"), four (n "ys")])).applyAll (small ++ [.read "vx" "xs" [], .read "vy" "ys" []]))
  [.form "ra" "xs" [] (.ref (.arr u64)) none, .declare "r" "r" "ra" "r1", .declare "t" "t" "vx" "t1"]
  [.form "rb" "ys" [] (.ref (.arr u64)) none, .declare "r" "r" "rb" "r2", .declare "t" "t" "vy" "t2"])
#eval timed "526" (fun _ => decide (derived arrays (four (deref "r"))))
#eval timed "529" (fun _ => decide (derived arrays (upto (deref "r") 5)))

end Clauses

/-! ## A call that passes on a reference parameter -/

namespace Forwarded

/-- `fn bump(p: &Pair) { bump(p: p); }`. -/
def pair : St := callContinuation stSetting ((stateAtEntry stSetting { sig [("p", .ref .pair, true)]
    [is (lo (deref "p")) 6, is (hi (deref "p")) 7] with fn := "bump" }).applyAll [.read "vp" "p" []]) (call "bump" "p" "vp" .pair)
#eval timed "542" (fun _ => decide (!derived pair (is (lo (deref "p")) 6)))

/-- `fn setSecond(q: &Array<Pair>, ..) { bump(p: &q^[i]); }`. -/
def item (x : String) : Term := .index (deref "q") (n x)
def every (f : Term → Term) (z : Int) (guards : List Rel := []) : Stated := all "a" (len (deref "q")) (le (f (item "a")) (lit z)) guards
def start (reqs : List Stated) : St := (stateAtEntry stSetting { sig [("q", .ref (.arr .pair), true), ("i", u64, false), ("j", u64, false)]
    ([.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j"))] ++ reqs)
    with fn := "setSecond" }).applyAll [.read "vi" "i" [], .lit "one" (u 1) u64]
def element (reqs : List Stated) : St :=
  callContinuation stSetting ((start reqs).applyAll [.form "re" "q^" [.index "vi"] (.ref .pair) none]) (call "bump" "p" "re" .pair)
def known : List Stated := [is (hi (item "i")) 7, is (lo (item "j")) 6, is (lo (item "i")) 6, is (len (deref "q")) 9]
#eval timed "555" (fun _ => decide (derived (element known) (is (len (deref "q")) 9)))
#eval timed "558" (fun _ => decide (!derived (element [every hi 5, every lo 5]) (every hi 4)))

/-- `loop invariant forall a in 0..q^.len: q^[a].lo <= 5 { set q^[i].lo = 1; }`: what
the next header input owes. -/
def loop : St := header stSetting ObligationProblem.derives (start [every lo 5])
  { name := "L", writes := [("q^", { path := [.index "*", .field "lo"] })],
    invariants := [match every lo 5 with | .range c => .range c | .rel r => .rel "r" r] }
#eval timed "567" (fun _ => decide (derived loop (every lo 5)))
def body : St := loop.applyAll [.write "q^" [.index "vi", .field "lo"] (.value "one") "q1"]
#eval timed "571" (fun _ => decide (!derived body (every lo 4)))

/-- `let r = if m < 10 { &q^[i] } else { &q^[j] };`, then the call. -/
def choice : St :=
  let st := (stateAtEntry stSetting { sig [("q", .ref (.arr .pair), true), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    ([.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j"))] ++ known)
    with fn := "setSecond" }).applyAll (small ++ [.read "vi" "i" [], .read "vj" "j" []])
  callContinuation stSetting ((ite st
    [.form "ra" "q^" [.index "vi"] (.ref .pair) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "q^" [.index "vj"] (.ref .pair) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)
#eval timed "583" (fun _ => decide (!derived choice (is (lo (item "i")) 6)))

end Forwarded

/-! ## A row that names one element of its parameter

`setAt(p: &xs, i: vi)`, whose row is `writes(p[i])`. The place a call changes
ends before a subscript of the row's own (`Env.rowPlace`), so nothing of `xs` is
known after it, though every other element and the length are kept [STATE-3]
(#2093). -/

namespace RowElement

def st : St := callContinuation stSetting ((stateAtEntry stSetting (sig [("xs", .arr u64, false), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (n "xs"))), .rel (lt (n "j") (len (n "xs"))), .rel (.cmp .ne (n "i") (n "j")), is (at_ "xs" "j") 5,
     is (at_ "xs" "i") 5, is (len (n "xs")) 9])).applyAll [.read "vi" "i" [], .form "rx" "xs" [] (.ref (.arr u64)) none])
  { call "setAt" "p" "rx" (.arr u64) with
    values := [("i", "vi")], ctx := { params := [("p", .ref (.arr u64)), ("i", u64)], written := ["p"] }
    contract := { params := ["p", "i"], result := "result", requires := [], ensures := [] } }
#eval timed "604" (fun _ => decide (limit st (is (len (n "xs")) 9)))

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
#eval timed "632" (fun _ => decide (copies beside 6 8))
/-- `if k < 10 { set w.hi = 1; }`. -/
def lowered : St := later "inner" (acts [set_ "w" "hi" "one" "w1"]) st
#eval timed "637" (fun _ => decide (copies lowered 6 8))
/-- `if m < 10 { set w.hi = 1; }`, by the condition that chose the target. -/
def same : St := later "small" (acts [set_ "w" "hi" "one" "w1"]) st
#eval timed "642" (fun _ => decide (copies same 6 8))
/-- `if k < 10 { set r^.secret = 1; }`. -/
def through : St := later "inner" (acts [.through "vr" [.field "secret"] (.value "one") "g1"]) st
#eval timed "647" (fun _ => decide (reads through 6 8))
/-- `if k < 10 { bump(p: r); }`. -/
def called : St := later "inner" bump st
#eval timed "652" (fun _ => decide (derived called (is (hi (n "w")) 7) && derived called (is (hi (n "z")) 8)))
#eval timed "655" (fun _ => decide (!derived called (atMost (hi (deref "r")) 7)))
/-- `bump(p: r);` after the branch. -/
def after : St := bump beside
#eval timed "660" (fun _ => decide (derived after (atMost (hi (deref "r")) 8)))
def both : St := rebump called
#eval timed "664" (fun _ => decide (!derived both (is (lo (n "w")) 6) && !derived both (is (lo (n "z")) 6)))
/-- The header of a loop that writes `w.lo`. -/
def head : St := header stSetting (fun _ _ => false) st { name := "L", writes := [("w", { path := [.field "lo"] })] }
#eval timed "669" (fun _ => decide (!derived head (atMost (hi (deref "r")) 7) && !derived head (atMost (lo (deref "r")) 6)))

/-- The same between a reference to one of two elements and a call. -/
def elements : St :=
  Elements.bump (later "inner" (acts [Elements.set_ "vd" "one" "ws1"])
    (Elements.st.applyAll [.row "inner" "<" ["vd", "ten"] T.bool]))

/-! `q` is chosen by `k` as `r` is by `m`, of the same two roots. -/

/-- `let r = if m < 10 { &w } else { &z }; let q = if k < 10 { &w } else { &z };`. -/
def two : St :=
  (join stSetting "K" st
    [st.applyAll [.branch "inner" true "then2", .form "qw" "w" [] (.ref .pair) none, .declare "q" "q" "qw" "q1"],
     st.applyAll [.branch "inner" false "else2", .form "qz" "z" [] (.ref .pair) none, .declare "q" "q" "qz" "q2"]]).applyAll [.read "vq" "q" []]
/-- `set q^.secret = 1;`. -/
def viaOther : St := two.applyAll [.through "vq" [.field "secret"] (.value "one") "g1"]
#eval timed "687" (fun _ => decide (derived viaOther (is (hi (n "w")) 7) && derived viaOther (is (hi (n "z")) 8)))
#eval timed "690" (fun _ => decide (tight viaOther 6 8))
/-- `bump(p: q);`, and `bump(p: r);` after it. -/
def callOther : St := callContinuation stSetting two (call "bump" "p" "vq" .pair)
#eval timed "695" (fun _ => decide (derived (copy callOther "hi") (atMost (n "c") 8)))
#eval timed "698" (fun _ => decide (!derived (rebump callOther) (is (lo (n "w")) 6) && !derived (rebump callOther) (is (lo (n "z")) 6)))
/-- `set r^.secret = 1;` twice. -/
def again2 : St := st.applyAll [.through "vr" [.field "secret"] (.value "one") "g1", .through "vr" [.field "secret"] (.value "one") "g2"]
#eval timed "703" (fun _ => decide (tight again2 6 8))

/-- A call through `&w` itself after `if k < 10 { set w.secret = 1; }`. -/
def direct (s : St) : St := callContinuation stSetting (s.applyAll [.form "rd" "w" [] (.ref .pair) none]) (call "bump" "p" "rd" .pair)
#eval timed "709" (fun _ => decide (derived (direct through) (is (hi (n "w")) 7) && derived (direct through) (is (hi (n "z")) 8)))
/-- The branch alone, read in the root. -/
def plainJoin : St := later "inner" (acts [set_ "w" "secret" "one" "w1"]) fork
#eval timed "714" (fun _ => decide (!derived plainJoin (is (hi (n "w")) 6)))
/-- And a second one, with no reference. -/
def joinTwice : St := join stSetting "K2" plainJoin
  [plainJoin.applyAll [.branch "small" true "t3", set_ "w" "secret" "one" "w2"], plainJoin.applyAll [.branch "small" false "e3"]]
/-- The second branch changes `w.hi`: only what both of its paths hold is known. -/
def joinLowered : St := join stSetting "K2" plainJoin
  [plainJoin.applyAll [.branch "small" true "t3", set_ "w" "hi" "one" "w2"], plainJoin.applyAll [.branch "small" false "e3"]]
#eval timed "723" (fun _ => decide (derived joinLowered (atMost (hi (n "w")) 7) && derived joinLowered (is (lo (n "w")) 6)))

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
#eval timed "745" (fun _ => decide (derived (over true [four (vs true), mirrored true]) (mirrored true)))
/-- `forall k in 0..4: v[3 - k] <= z` from `forall k in 0..4: v[k] <= 5`. -/
def reversed (r : Bool) (z : Int) : Stated := all "k" (lit 4) (le (at' r (.sub (lit 3) (n "k"))) (lit z))
def firstOf (r : Bool) : Stated := all "k" (lit 4) (le (at' r (n "k")) (lit 5))
#eval timed "751" (fun _ => decide (derived (over true [four (vs true), firstOf true]) (reversed true 5)))
/-- `forall k in 0..4: v[i + k] >= 0, v[3 - k] >= 0`. -/
def twoForms (r : Bool) : Stated :=
  .range { name := "forms", guards := [], binders := [{ var := "k", lo := lit 0, hi := lit 4 }],
           concl := [pos (at' r (.add (n "i") (n "k"))), pos (at' r (.sub (lit 3) (n "k")))] }
#eval timed "758" (fun _ => decide (derived (over true [four (vs true), room (vs true)]) (twoForms true)))
/-- `forall k in 0..4: v[i - k] >= 0`, `3 <= i < v.len`. -/
def down (r : Bool) (top : Int := 4) : Stated := all "k" (lit top) (pos (at' r (.sub (n "i") (n "k"))))
def high (r : Bool) : List Stated := [.rel (lt (n "i") (len (vs r))), .rel (ge (n "i") (lit 3))]
#eval timed "764" (fun _ => decide (derived (over true (high true)) (down true)))
/-- `forall k in 0..9 when i + k < v.len: v[i + k] >= 0`. -/
def guarded (r : Bool) (op : Cmp := .lt) : Stated :=
  all "k" (lit 9) (pos (at' r (.add (n "i") (n "k")))) [.cmp op (.add (n "i") (n "k")) (len (vs r))]
#eval timed "770" (fun _ => decide (derived (over true []) (guarded true)))
/-- `forall x in 0..2, y in 0..2: v[x + y] >= 0`, `v.len >= 4`. -/
def summed (r : Bool) : Stated := clause2 2 2 [pos (at' r (.add (n "x") (n "y")))]
-- No subscript is a binder alone, and none adds one to values outside the clause (`moveOf`).
#eval timed "776" (fun _ => decide (limit (over true [four (vs true)]) (summed true)))

/-- `forall k in 0..4: v^[i + k] <= p^[k]`, a run of one parameter and another. -/
def copied (op : Cmp := .le) : Stated := all "k" (lit 4) (.cmp op (.index (deref "v") (.add (n "i") (n "k"))) (.index (deref "p") (n "k")))
def rooms : List Stated := [room (deref "v"), four (deref "p")]
#eval timed "783" (fun _ => decide (!derived (on (.arr u64) (rooms ++ [copied])) (copied .lt)))

/-- `forall k in 0..9 when k < v.len: v[k] <= z`. -/
def short (r : Bool) (c : Rel) (op : Cmp := .lt) : Stated := all "k" (lit 9) c [.cmp op (n "k") (len (vs r))]
def cap (r : Bool) (z : Int) : Rel := le (at' r (n "k")) (lit z)
#eval timed "790" (fun _ => decide (derived (over false []) (short false (pos (at' false (n "k"))))))
#eval timed "793" (fun _ => decide (derived (over false [short false (cap false 5)]) (short false (cap false 5))))
#eval timed "796" (fun _ => decide (derived (over true [short true (cap true 5), .rel (ge (len (vs true)) (lit 0))]) (short true (cap true 5))))

/-! ### An element a clause reads under its binder -/

def inLen : Stated := .rel (lt (n "i") (len (deref "v")))
def los : Stated := all "k" (len (deref "v")) (le (lo (.index (deref "v") (n "k"))) (lit 5))
def one (f : Term → Term) (z : Int) : Stated := .rel (le (f (.index (deref "v") (n "i"))) (lit z))
#eval timed "805" (fun _ => decide (derived (on (.arr .pair) [inLen, los]) (one lo 5)))
#eval timed "808" (fun _ => decide (!derived (on (.arr .pair) [los]) (one lo 5)))
/-- `v^[i][i]` from the clause over each `v^[x][y]`. -/
def cell (z : Int) : Stated := .rel (le (.index (.index (deref "v") (n "i")) (n "i")) (lit z))
def cellIn : List Stated := [inLen, .rel (lt (n "i") (len (.index (deref "v") (n "i")))), Clauses.cells 5]
/-- `v^[p^[i]] <= 5`, `p^[i] < 4`. -/
def via (z : Int) : Stated := .rel (le (.index (deref "v") (.index (deref "p") (n "i"))) (lit z))
def viaIn : List Stated := [four (deref "v"), .rel (lt (n "i") (len (deref "p"))), .rel (lt (.index (deref "p") (n "i")) (lit 4)), first 5]
#eval timed "817" (fun _ => decide (derived (on (.arr u64) viaIn) (via 5)))
-- `entry(v^[i]) <= 5`.
#eval timed "821" (fun _ => decide (!derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (.rel (le (.entry (.index (deref "v") (n "i"))) (lit 4)))))

/-! ### Variants -/

def ops (r : Bool) (reqs : List Stated) : St := Payloads.array r reqs
def isNot (r : Bool) (x v : String) : Rel := .isV (Payloads.el r x) true v
/-- `forall k in 0..ops.len: ops[k] is not Halt`. -/
def noHalt (r : Bool) : Stated := all "k" (Payloads.top r) (isNot r "k" "Halt")
#eval timed "831" (fun _ => decide (!derived (ops true [Payloads.under true, noHalt true]) (branch (Payloads.el true "i"))))
/-- `forall k in 0..ops.len when ops[k] is not Halt, ops[k] is not Jump: ops[k].Branch.c >= 0`. -/
def excluded (r : Bool) (gs : List String) : Stated := all "k" (Payloads.top r) (pos (bc (Payloads.el r "k"))) (gs.map (isNot r "k"))
#eval timed "836" (fun _ => decide (!derived (ops true []) (excluded true ["Halt"])))

/-- `setSecond(q: &q^[i].Branch.t);`, a variant's field of an element of a parameter's referent. -/
def item (x : String) : Term := .index (deref "q") (n x)
def through : St := callContinuation stSetting ((stateAtEntry stSetting { sig [("q", .ref (.arr .insn), true), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j")),
     branch (item "i"), branch (item "j"), is (bc (item "i")) 4, is (bt (item "i")) 3, is (bt (item "j")) 5]
    with fn := "setSecond" }).applyAll [.read "vi" "i" [], .form "re" "q^" [.index "vi", .payload "Branch" "t"] (.ref u64) none])
  (call "setSecond" "q" "re" u64)
#eval timed "847" (fun _ => decide (derived through (is (bt (item "j")) 5)))

/-- `let r = if m < 10 { &ops[i] } else { &ops[j] };`, both holding `Branch`. -/
def chosen (g : String) : St := (ite ((stateAtEntry stSetting (sig [("ops", .arr .insn, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ops"))), .rel (lt (n "j") (len (n "ops"))), branch (at_ "ops" "i"), .rel (.isV (at_ "ops" "j") false g),
     .rel (le (bc (at_ "ops" "i")) (lit 3)), .rel (le (bc (at_ "ops" "j")) (lit 4))])).applyAll (small ++ [.read "vi" "i" [], .read "vj" "j" []]))
  [.form "ra" "ops" [.index "vi"] (.ref .insn) none, .declare "r" "r" "ra" "r1"]
  [.form "rb" "ops" [.index "vj"] (.ref .insn) none, .declare "r" "r" "rb" "r2"])
#eval timed "857" (fun _ => decide (derived (chosen "Branch") (.rel (le (bc (deref "r")) (lit 4)))))

end Forms

/-! ## Reads in a clause that name no binder, or not every one -/

namespace Closed

open Clauses (on four)
open Forms (vs at' over cap)

/-- `forall k in 0..v.len: v[0] <= v[k]`: the first is the least. -/
def least (r : Bool) (op : Cmp := .le) : Stated := all "k" (len (vs r)) (.cmp op (at' r (lit 0)) (at' r (n "k")))
#eval timed "872" (fun _ => decide (derived (over false [least false]) (least false)))
/-- `forall k in 0..v.len: v[k] <= v[v.len - 1]`: the last is the greatest. -/
def greatest (r : Bool) (op : Cmp := .le) : Stated := all "k" (len (vs r)) (.cmp op (at' r (n "k")) (at' r (.sub (len (vs r)) (lit 1))))
#eval timed "877" (fun _ => decide (derived (over false [greatest false]) (greatest false)))
/-- `forall k in 0..9 when k < v.len, v[0] <= 3: v[k] <= z`. -/
def ifFirst (r : Bool) (z : Int) (gs : List Rel := [lt (n "k") (len (vs r)), le (at' r (lit 0)) (lit 3)]) : Stated := all "k" (lit 9) (cap r z) gs
#eval timed "882" (fun _ => decide (derived (over false [four (vs false), ifFirst false 5]) (ifFirst false 5)))
#eval timed "885" (fun _ => decide (!derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 5 [lt (n "k") (len (vs true))])))
/-- `forall x in 0..9, y in 0..9 when x < y, y < v.len: v[x] <= v[y]`. -/
def sorted (r : Bool) (op : Cmp := .le) : Stated :=
  .range { name := "sorted", guards := [lt (n "x") (n "y"), lt (n "y") (len (vs r))], concl := [.cmp op (at' r (n "x")) (at' r (n "y"))],
           binders := [{ var := "x", lo := lit 0, hi := lit 9 }, { var := "y", lo := lit 0, hi := lit 9 }] }
#eval timed "892" (fun _ => decide (!derived (over true [sorted true]) (sorted true .lt)))
/-- `forall k in 0..9 when k < v^.len, k < p^.len: v^[k] <= p^[k]`. -/
def pointwise (op : Cmp := .le) (gs : List Rel := [lt (n "k") (len (deref "v")), lt (n "k") (len (deref "p"))]) : Stated :=
  all "k" (lit 9) (.cmp op (.index (deref "v") (n "k")) (.index (deref "p") (n "k"))) gs
#eval timed "898" (fun _ => decide (!derived (on (.arr u64) [pointwise]) (pointwise .le [lt (n "k") (len (deref "v"))])))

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
#eval timed "930" (fun _ => decide (copies (chain 1 start) 6 8))
#eval timed "933" (fun _ => decide (derived (copy (chain 2 start) "lo") (atMost (n "c") 6)))
#eval timed "936" (fun _ => decide (w7z8 (chain 7 start)))
/-- `m` times `if .. { set r^.secret = 1; }`, and `m` times `if .. { bump(p: r); }`. -/
def chainR (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [through "secret" "one" s!"g{i}"]) id st) start
def chainB (m : Nat) : St := (List.range m).foldl (fun st i => iff i (bump i) id st) start
#eval timed "942" (fun _ => decide (w7z8 (chainR 3) && reads (chainR 3) 6 8))
#eval timed "945" (fun _ => decide (tight (chainR 3) 6 8))
#eval timed "948" (fun _ => decide (derived (chainR 6) (atMost (hi (deref "r")) 8)))

/-- An `if` inside each arm of an `if`, each writing through `r` or calling. -/
def inside : St := iff 0 (fun st => iff 1 (acts [through "secret" "one" "g1"]) (bump 1) st)
  (fun st => iff 2 (acts [set_ "w" "secret" "one" "w2"]) (acts [set_ "z" "lo" "one" "z2"]) st) start
#eval timed "955" (fun _ => decide (derived inside (atMost (hi (deref "r")) 8)))
/-- The same where one of the four paths changes `w.hi`. -/
def insideHi : St := iff 0 (fun st => iff 1 (acts [set_ "w" "hi" "one" "w1"]) (bump 1) st)
  (fun st => iff 2 (acts [set_ "w" "secret" "one" "w2"]) id st) start
#eval timed "961" (fun _ => decide (derived insideHi (atMost (hi (n "w")) 7) && derived insideHi (is (hi (n "z")) 8)))

/-! Loops between branches, and branches in a loop's body. -/
def loop (l : String) (ws : List (String × ChangedPlace)) (st : St) : St := header stSetting (fun _ _ => false) st { name := l, writes := ws }
def secrets : List (String × ChangedPlace) := [("w", { path := [.field "secret"] }), ("z", { path := [.field "secret"] })]
def los : List (String × ChangedPlace) := [("w", { path := [.field "lo"] }), ("z", { path := [.field "lo"] })]
def between : St := loop "L2" los (iff 1 (acts [through "secret" "one" "g1"]) id (loop "L1" secrets (chain 1 start)))
#eval timed "970" (fun _ => decide (derived (copy between "hi") (atMost (n "c") 8)))
/-- `loop { if .. { bump(p: r); } if .. { set r^.secret = 1; } }`, after its body. -/
def body : St := iff 1 (acts [through "secret" "one" "g1"]) id (iff 0 (bump 0) id (loop "L" (secrets ++ los) start))
#eval timed "975" (fun _ => decide (w6z7 body && !derived body (atMost (hi (deref "r")) 7) && !derived body (is (lo (n "z")) 6)))
/-- A loop that changes `w.hi` between two branches that do not. -/
def loopHi : St := iff 1 (acts [set_ "w" "secret" "one" "w9"]) id (loop "L" [("w", { path := [.field "hi"] })] (chain 1 start))

/-! A change of the field itself, before or after steps beside it. After two branches
beside it the bound of the field is lost (`limit`, #2093). -/
def early : St := chain 3 (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id start)
#eval timed "984" (fun _ => decide (derived early (atMost (hi (n "w")) 7) && derived early (atMost (hi (deref "r")) 8)))
def late : St := iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start)
#eval timed "988" (fun _ => decide (limit late (atMost (hi (deref "r")) 8)))
#eval timed "991" (fun _ => decide (derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id start)) (atMost (hi (n "w")) 7)))
/-- Each arm of one `if` writes `w.hi`, both the same number. -/
def equal : St := chain 2 (iff 5 (acts [set_ "w" "hi" "one" "v5"]) (acts [set_ "w" "hi" "one" "v6"]) start)
#eval timed "996" (fun _ => decide (derived equal (is (hi (n "w")) 1)))

/-! Copies: `let t = w;`, `set w = t;` and `let t = r^;` among the branches. A write to
one field of the last loses the others (`limit`, #2093). -/
def snapshot (x : String) (v ver : String) : List (Act stSetting) := [.read v x [], .declare "t" "t" v ver]
def copied : St := iff 5 (acts [.write "t" [.field "secret"] (.value "one") "t5"]) id ((chain 2 start).applyAll (snapshot "w" "vt" "t0"))
#eval timed "1004" (fun _ => decide (!derived copied (is (hi (n "t")) 8)))
def back : St := chain 2 ((iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (start.applyAll (snapshot "w" "vt" "t0"))).applyAll [.read "vb" "t" [], .write "w" [] (.value "vb") "w9"])
def whole (m : Nat) : St := iff 5 (acts [.write "t" [.field "secret"] (.value "one") "t5"]) id
  ((chainR m).applyAll [.readThrough "vt" "vr" [], .declare "t" "t" "vt" "t0"])
#eval timed "1010" (fun _ => decide ((whole 0).WellFormed && (copy (chain 3 start) "hi").WellFormed && late.WellFormed))
def wholeOnly : St := start.applyAll [.readThrough "vt" "vr" [], .declare "t" "t" "vt" "t0"]
#eval timed "1014" (fun _ => decide (limit (whole 0) (atMost (hi (n "t")) 8)))
#eval timed "1017" (fun _ => decide (!derived (whole 2) (atMost (hi (n "t")) 7)))

/-! Elements: the same behind a subscript, with the length and a range fact. -/
def among : St := (ite ((stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++ (Elements.names ++ flags).map (fun x => (x, u64, false))) Elements.known)).applyAll
    (small ++ Elements.names.map (fun x => (.read s!"v{x}" x [] : Act stSetting)) ++ [.lit "one" (u 1) u64]))
  (Elements.to "i") (Elements.to "j")).applyAll [.read "vr" "r" []]
def elem (i : Nat) (x f : String) : Act stSetting := .write "ws" [.index x, .field f] (.value "one") s!"ws{i}"
def elements : St := iff 3 (bump 3) id (iff 2 (acts [elem 2 "vd" "secret"]) id (iff 1 (acts [elem 1 "vi" "secret"]) id among))
#eval timed "1027" (fun _ => decide (derived elements (.rel (le (hi (deref "r")) (lit 8)))))
def ranged (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [elem i "vi" "lo"]) id st)
  ((stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++ ("i" :: flags).map (fun x => (x, u64, false)))
    [.rel (lt (n "i") (len (n "ws"))), Elements.every lo 5, Elements.every hi 5])).applyAll (small ++ [.read "vi" "i" [], .lit "one" (u 9) u64]))
#eval timed "1033" (fun _ => decide (derived (ranged 1) (Elements.every hi 5)))
#eval timed "1036" (fun _ => decide ((ranged 2).WellFormed && derived (ranged 2) (.rel (le (hi (at_ "ws" "i")) (lit 5)))))
/-- `bump(p: &ws[i]);` in two branches. -/
def calls : St := (List.range 2).foldl (fun st i => iff i (fun st => callContinuation stSetting st
    { call "bump" "p" "ri" .pair with result := s!"b{i}", site := s!"call{i}" }) id st) ((ranged 0).applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none])
#eval timed "1042" (fun _ => decide (derived calls (Elements.every hi 5)))
#eval timed "1045" (fun _ => decide (derived (ranged 2) (Elements.every hi 5)))

/-- `if .. { set xs[0] = 1; }` `m` times: `xs[1]` is one value, the subscripts being literals
[STATE-3]. It is lost after two (`limit`, #2093). -/
def literals (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [.write "xs" [.index "zero"] (.value "one") s!"xs{i}"]) id st)
  ((stateAtEntry stSetting (sig ([("xs", .arr u64, false), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (len (n "xs")) 4, is (.index (n "xs") (lit 1)) 5, is (.index (n "xs") (lit 0)) 5])).applyAll (small ++ [.lit "zero" (u 0) u64, .lit "one" (u 1) u64]))
#eval timed "1054" (fun _ => decide (derived (literals 1) (is (.index (n "xs") (lit 1)) 5)))
#eval timed "1057" (fun _ => decide (!derived (literals 2) (is (.index (n "xs") (lit 0)) 5)))

/-! A variant's field, and a parameter's referent. -/
def variants : St := (List.range 3).foldl (fun st i => iff i (acts [.write "e" [.payload "Branch" "t"] (.value "one") s!"e{i}"]) id st)
  ((stateAtEntry stSetting (sig ([("e", .insn, false), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [Payloads.branch (n "e"), is (Payloads.bt (n "e")) 3, is (Payloads.bc (n "e")) 4])).applyAll (small ++ [.lit "one" (u 1) u64]))
#eval timed "1065" (fun _ => decide (!derived variants (is (Payloads.bt (n "e")) 3)))
def referent : St := (List.range 3).foldl (fun st i => iff i (fun st => callContinuation stSetting st
    { call "bump" "p" "vp" .pair with result := s!"b{i}", site := s!"call{i}" }) id st)
  ((stateAtEntry stSetting { sig ([("p", .ref .pair, true), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (lo (deref "p")) 6, is (hi (deref "p")) 7] with fn := "bump" }).applyAll (small ++ [.read "vp" "p" []]))

end Chains

end KeptFactsCornersTesting

