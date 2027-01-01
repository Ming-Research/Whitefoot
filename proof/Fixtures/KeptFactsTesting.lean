import Fixtures.HeaderFactsTesting
import Fixtures.WindowLaws

/-!
# What a write, a call and a reference leave known (#2071)

STATE-3 keeps every place a step does not change, gives a write through a
reference of several paths to the target that is selected, and reads `r^` from
that target; STATE-6 gives a reference parameter's referent a value of its
type. Beside each obligation that follows is a near one that is false at some
arrival, which must not be derived. `limit` marks one that follows and that
the translation does not give, as in `DerivedObligationsTesting.lean`.
-/

namespace KeptFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)

def defined {σ : StateSetting} (st : State σ) (t : Term) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.defined .localInvariant 0 t)

/-- A call through the reference value `ref`, for the parameter `p`. -/
def call (callee p ref : String) (ty : T) : CallInfo stSetting :=
  { callee, values := [], refs := [(p, ref)], ctx := { params := [(p, .ref ty)], written := [p] },
    contract := { params := [p], result := "result", requires := [], ensures := [] },
    result := "got", resultTy := u64, site := "call" }

/-! ## A range fact and a reference of two paths, from the earlier states -/

namespace Earlier

open DerivedObligationsTesting.References (st upto joined)

-- `forall k in 0..q^.len: q^[k] <= 5` after `set q^[i] = 1;`.
#guard derived st (upto 5)
#guard !derived st (upto 4)
-- `r^` read in the relation itself.
#guard derived joined (.rel (le (deref "r") (lit 4)))
#guard !derived joined (.rel (le (deref "r") (lit 3)))

end Earlier

/-! ## A reference to one of two roots -/

namespace TwoTargets

def pairActs : List (Act stSetting) :=
  [.lit "six" (u 6) u64, .lit "seven" (u 7) u64, .lit "eight" (u 8) u64, .lit "zero" (u 0) u64,
   .construct "v" 0 [(.field "lo", "six"), (.field "hi", "seven"), (.field "secret", "zero")] .pair,
   .construct "v'" 0 [(.field "lo", "six"), (.field "hi", "eight"), (.field "secret", "zero")] .pair]

/-- `let r = if m < 10 { &w } else { &z };`, `w` being `{6, 7, 0}` and `z` `{6, 8, 0}`. -/
def st : St := ite ((stateAtEntry stSetting (sig [("m", u64, false)])).applyAll
    (pairActs ++ [.declare "w" "w" "v" "w0", .declare "z" "z" "v'" "z0"] ++ small))
  [.form "rw" "w" [] (.ref .pair) none, .declare "r" "r" "rw" "r1"]
  [.form "rz" "z" [] (.ref .pair) none, .declare "r" "r" "rz" "r2"]
#guard derived st (.rel (eq (lo (deref "r")) (lit 6)))
#guard !derived st (.rel (eq (lo (deref "r")) (lit 7)))
#guard derived st (.rel (le (hi (deref "r")) (lit 8)))
#guard !derived st (.rel (le (hi (deref "r")) (lit 7)))

/-- `bump(p: r);`, which writes `p^.lo` alone. -/
def called : St := callContinuation stSetting (st.applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)
#guard derived called (.rel (eq (hi (n "w")) (lit 7)))
#guard derived called (.rel (eq (hi (n "z")) (lit 8)))
#guard !derived called (.rel (eq (lo (n "w")) (lit 6)))
#guard !derived called (.rel (eq (lo (n "z")) (lit 6)))

/-- `let r = if m < 10 { &w.lo } else { &w.hi }; setSecond(q: r);`: two places
of one root, of which the call changes the one selected. -/
def within : St := callContinuation stSetting
  ((ite ((stateAtEntry stSetting (sig [("m", u64, false)])).applyAll (pairActs ++ [.declare "w" "w" "v" "w0"] ++ small))
    [.form "ra" "w" [.field "lo"] (.ref u64) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "w" [.field "hi"] (.ref u64) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []])
  (call "setSecond" "q" "vr" u64)
#guard derived within (.rel (eq (.field (n "w") "secret") (lit 0)))
#guard !derived within (.rel (eq (lo (n "w")) (lit 6)))
#guard !derived within (.rel (eq (hi (n "w")) (lit 7)))
/-- The same call again. -/
def withinTwice : St := callContinuation stSetting within
  { call "setSecond" "q" "vr" u64 with result := "got2", site := "call2" }
#guard derived withinTwice (.rel (eq (.field (n "w") "secret") (lit 0)))
#guard !derived withinTwice (.rel (eq (lo (n "w")) (lit 6)))

/-- One target of `r` is the referent of a parameter, of which nothing says
that it holds the variant. -/
def variants (reqs : List Stated) : St := ite ((stateAtEntry stSetting
    (sig [("a", .ref .insn, true), ("b", .ref .insn, true), ("m", u64, false)] reqs)).applyAll small)
  [.read "ra" "a" [], .declare "r" "r" "ra" "r1"] [.read "rb" "b" [], .declare "r" "r" "rb" "r2"]
def branches (x : String) : Stated := .rel (.isV (deref x) false "Branch")
#guard derived (variants [branches "a", branches "b"]) (branches "r")
#guard !derived (variants [branches "a"]) (branches "r")
#guard !defined (variants [branches "a"]) (.payload (deref "r") "Branch" "c")

/-- `let r = if m < 10 { a } else { b };`, two reference parameters. -/
def params (ty : T) (reqs : List Rel) : St := ite ((stateAtEntry stSetting
    (sig [("a", .ref ty, true), ("b", .ref ty, true), ("m", u64, false)] (reqs.map .rel))).applyAll small)
  [.read "ra" "a" [], .declare "r" "r" "ra" "r1"] [.read "rb" "b" [], .declare "r" "r" "rb" "r2"]
def numbers : St := params u64 [le (deref "a") (lit 3), le (deref "b") (lit 4)]
#guard derived numbers (.rel (le (deref "r") (lit 4)))
#guard !derived numbers (.rel (le (deref "r") (lit 3)))
def los : List Rel := [eq (lo (deref "a")) (lit 6), eq (lo (deref "b")) (lit 6)]
def pairs : St := params .pair (eq (deref "a") (deref "b") :: los)
#guard derived pairs (.rel (eq (lo (deref "r")) (lit 6)))
#guard !derived pairs (.rel (eq (hi (deref "r")) (lit 6)))
-- Clauses that read `a^.lo` and `b^.lo` alone give that part of `r^`, and no other.
#guard derived (params .pair los) (.rel (eq (lo (deref "r")) (lit 6)))
#guard !derived (params .pair los) (.rel (eq (lo (deref "r")) (lit 5)))
#guard !derived (params .pair [eq (lo (deref "a")) (lit 6)]) (.rel (eq (lo (deref "r")) (lit 6)))
#guard !derived (params .pair [eq (lo (deref "a")) (lit 6), eq (lo (deref "b")) (lit 7)])
  (.rel (eq (lo (deref "r")) (lit 6)))
#guard !derived (params .pair los) (.rel (eq (hi (deref "r")) (lit 6)))

end TwoTargets

/-! ## A reference to an element -/

namespace Element

def known : List Stated := [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))),
  .rel (.cmp .ne (n "i") (n "j")), .rel (eq (hi (at_ "ws" "i")) (lit 7)), .rel (eq (lo (at_ "ws" "j")) (lit 6)),
  .rel (eq (lo (at_ "ws" "i")) (lit 6)), .rel (eq (len (n "ws")) (lit 9))]
def before : St := (stateAtEntry stSetting
    (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false)] known)).applyAll
  [.read "vi" "i" [], .form "re" "ws" [.index "vi"] (.ref .pair) none]

/-- `bump(p: &ws[i]);`. -/
def once : St := callContinuation stSetting before (call "bump" "p" "re" .pair)
#guard derived once (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard derived once (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard derived once (.rel (eq (len (n "ws")) (lit 9)))
#guard !derived once (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- The same reference passed twice: the second call finds a version later
than the one the reference was formed in. -/
def twice : St := callContinuation stSetting once { call "bump" "p" "re" .pair with result := "got2", site := "call2" }
#guard derived twice (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard derived twice (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard !derived twice (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- `let r = &ws[i]; if m < 10 { set ws[m].hi = 1; } bump(p: r);`: a joined
version lies between the reference's formation and the call. The branch says
that `m` is neither `i` nor `j`. -/
def forked : St := ite ((stateAtEntry stSetting
    (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
      (known ++ [.rel (lt (n "m") (len (n "ws"))), .rel (.cmp .ne (n "m") (n "i")), .rel (.cmp .ne (n "m") (n "j"))]))).applyAll
    ([.read "vi" "i" [], .form "re" "ws" [.index "vi"] (.ref .pair) none] ++ small))
  [.lit "one" (u 1) u64, .write "ws" [.index "vm", .field "hi"] (.value "one") "ws1"] []
#guard derived forked (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
def afterFork : St := callContinuation stSetting forked (call "bump" "p" "re" .pair)
#guard derived afterFork (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard derived afterFork (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard derived afterFork (.rel (eq (len (n "ws")) (lit 9)))
#guard !derived afterFork (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- `let r = &ws[i]; loop invariant ws[j].lo == 6, ws[i].lo == 6 { bump(p: r); }`:
a header version lies between. The second invariant is not kept by the body. -/
def head : St := header stSetting ObligationProblem.derives before
  { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })],
    invariants := [.rel "other" (eq (lo (at_ "ws" "j")) (lit 6)), .rel "own" (eq (lo (at_ "ws" "i")) (lit 6)),
      .rel "field" (eq (hi (at_ "ws" "i")) (lit 7))] }
#guard derived head (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
def inLoop : St := callContinuation stSetting head (call "bump" "p" "re" .pair)
#guard derived inLoop (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard derived inLoop (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard !derived inLoop (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- A loop between the two, whose body changes the place `c` of `ws`. The call
runs on the state at its header. -/
def afterLoop (c : ChangedPlace) : St :=
  callContinuation stSetting (HeaderFactsTesting.headed before [("ws", c)]) (call "bump" "p" "re" .pair)
#guard derived (afterLoop { path := [.index "*", .field "hi"] }) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard !derived (afterLoop { path := [.index "*", .field "hi"] }) (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-! A window of numbers that a step changes between the two, by the window's
kind. Finding an element of a ring reads the start and the capacity, so after a
change of either the reference leads to an element of another subscript, and the
call may change the one at `j`. -/

abbrev win (k : HeaderFactsTesting.Windows.Kind) : StateSetting :=
  HeaderFactsTesting.Windows.setting k (HeaderFactsTesting.Windows.readsOf k)
def inside (x i : String) : Rel := lt (n i) (len (n x))
def element : Stated := .rel (eq (at_ "w" "j") (lit 5))
def own : Stated := .rel (eq (at_ "w" "i") (lit 5))
def length : Stated := .rel (eq (len (n "w")) (lit 2))
/-- `let r = &w[i];`, then `step`, then `setSecond(q: r);` where `calls`. -/
def inWindow (k : HeaderFactsTesting.Windows.Kind) (step : State (win k) → State (win k)) (calls := true) : State (win k) :=
  let st := step ((stateAtEntry (win k)
    { fn := "f", ctx := {}
      params := [("w", T.arr u64, false), ("v", T.arr u64, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
      contract := { params := ["w", "v", "i", "j", "m"], result := "result", ensures := [],
                    requires := [.rel (inside "w" "i"), .rel (inside "w" "j"), .rel (inside "v" "i"), .rel (inside "v" "j"),
                      .rel (.cmp .ne (n "i") (n "j")), element, own, length,
                      .rel (eq (at_ "v" "j") (lit 5)), .rel (eq (at_ "v" "i") (lit 5))] } }).applyAll
    [.read "vi" "i" [], .form "re" "w" [.index "vi"] (.ref u64) none, .read "vm" "m" [], .lit "ten" (u 10) u64,
     .row "small" "<" ["vm", "ten"] T.bool, .read "vv" "v" []])
  if !calls then st else callContinuation (win k) st
    { callee := "setSecond", values := [], refs := [("q", "re")], ctx := { params := [("q", .ref u64)], written := ["q"] },
      contract := { params := ["q"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
#guard [HeaderFactsTesting.Windows.Kind.plain, .ring, .paged].all fun k =>
  derived (inWindow k id) element && !derived (inWindow k id) own

/-- The header of a loop that changes the place `c` of `w`, and whose
invariants say, where `known`, that both elements are there and 5. -/
def loop (k : HeaderFactsTesting.Windows.Kind) (c : ChangedPlace) (known : Bool) (st : State (win k)) : State (win k) :=
  header (win k) (fun _ _ => known) st
    { name := "L", writes := [("w", c)],
      invariants := if known then [.rel "i" (inside "w" "i"), .rel "j" (inside "w" "j"),
        .rel "element" (eq (at_ "w" "j") (lit 5)), .rel "own" (eq (at_ "w" "i") (lit 5))] else [] }
def word (m : String) : ChangedPlace := { path := [], word := some m }
#guard derived (inWindow .ring (loop .ring { path := [.index "*"] } true)) element
#guard derived (inWindow .ring (loop .ring (word "head") true) false) element
#guard !derived (inWindow .ring (loop .ring (word "head") true)) element
-- The reference is not followed past a change of the capacity, which a plain
-- window's lookup does not read (#2093).
#guard limit (inWindow .plain (loop .plain (word "cap") false)) element
#guard limit (inWindow .plain (loop .plain (word "cap") false)) length
-- A lookup reads the length only to refuse a subscript.
#guard derived (inWindow .plain (loop .plain (word "len") true)) element
#guard derived (inWindow .ring (loop .ring (word "len") true)) element
#guard !derived (inWindow .plain (loop .plain (word "len") true)) own
#guard !derived (inWindow .ring (loop .ring (word "len") true)) own
#guard !derived (inWindow .plain (loop .plain (word "len") false)) length

/-- `set w = v;`, which gives a ring another start. -/
def replace : List (Act (win .ring)) := [.write "w" [] (.value "vv") "w1"]
def replaced (st : State (win .ring)) : State (win .ring) := st.applyAll replace
#guard derived (inWindow .ring replaced false) element
#guard !derived (inWindow .ring replaced) element
/-- `if m < 10 { set w = v; }`. -/
def replacedOnce (st : State (win .ring)) : State (win .ring) :=
  join (win .ring) "J" st [st.applyAll (.branch "small" true "then" :: replace), st.applyAll [.branch "small" false "else"]]
#guard derived (inWindow .ring replacedOnce false) element
#guard !derived (inWindow .ring replacedOnce) element

/-- A struct of two rings, `ws` and `log`. -/
def twoRel : RelSetting :=
  { HeaderFactsTesting.Windows.rel .ring with
    field := fun (t : T) f => match t, f with
      | .pair, "ws" => some (0, T.arr u64)
      | .pair, "log" => some (1, T.arr u64)
      | _, _ => none }
def twoWindows : StateSetting :=
  { win .ring with
    toRelSetting := twoRel
    partSteps := fun (t : T) => match t with
      | .pair => [(.field "ws", T.arr u64), (.field "log", T.arr u64)]
      | _ => []
    theoryContra := ObligationProblem.contra twoRel
    theorySup := ObligationProblem.sup twoRel }
def ws : Term := .field (n "s") "ws"
/-- `let r = &s.ws[i];`, the header of a loop that changes the places `cs` of `s`,
then `setSecond(q: r);` where `calls`. Where `known`, the loop's invariants say
that both elements are there and that the one at `j` is 5. -/
def besideLoop (cs : List ChangedPlace) (calls := true) (known := false) : State twoWindows :=
  let st := header twoWindows (fun _ _ => known) ((stateAtEntry twoWindows
    { fn := "f", ctx := {}, params := [("s", T.pair, false), ("i", u64, false), ("j", u64, false)]
      contract := { params := ["s", "i", "j"], result := "result", ensures := [],
                    requires := [.rel (lt (n "i") (len ws)), .rel (lt (n "j") (len ws)), .rel (.cmp .ne (n "i") (n "j")),
                      .rel (eq (.index ws (n "j")) (lit 5)), .rel (eq (.index ws (n "i")) (lit 5)),
                      .rel (eq (len ws) (lit 2))] } }).applyAll
    [.read "vi" "i" [], .form "re" "s" [.field "ws", .index "vi"] (.ref u64) none])
    { name := "L", writes := cs.map fun c => ("s", c),
      invariants := if known then [.rel "i" (lt (n "i") (len ws)), .rel "j" (lt (n "j") (len ws)),
        .rel "element" (eq (.index ws (n "j")) (lit 5))] else [] }
  if !calls then st else callContinuation twoWindows st
    { callee := "setSecond", values := [], refs := [("q", "re")], ctx := { params := [("q", .ref u64)], written := ["q"] },
      contract := { params := ["q"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
/-- `push(&s.log, x);`: a slot and the length of the other window. -/
def pushed : List ChangedPlace := [{ path := [.field "log", .index "*"] }, { path := [.field "log"], word := some "len" }]
/-- The start of some ring at or below `R`. -/
def someStart (R : SPath) : List ChangedPlace := [{ path := [], word := some "head", above := some R }]
def at5 (i : String) : Stated := .rel (eq (.index ws (n i)) (lit 5))
def besideFacts : List Stated := [at5 "j", .rel (eq (len ws) (lit 2))]
#guard besideFacts.all (derived (besideLoop pushed))
#guard besideFacts.all (derived (besideLoop (someStart [.field "log"])))
#guard [pushed, someStart [.field "log"]].all fun cs =>
  derived (besideLoop cs false) (at5 "i") && !derived (besideLoop cs) (at5 "i")
-- A change of `s.ws`, or of the start of a ring anywhere in `s`, may leave the
-- reference at the element that has the subscript `j` now.
def replacedInside : List ChangedPlace := [{ path := [.field "ws"] }]
#guard derived (besideLoop (someStart []) false true) (at5 "j")
#guard !derived (besideLoop (someStart []) true true) (at5 "j")
#guard derived (besideLoop replacedInside false true) (at5 "j")
#guard !derived (besideLoop replacedInside true true) (at5 "j")

end Element

/-! ## Reads through a reference parameter -/

namespace Parameter

def on (ty : T) (reqs : List Stated) (range := false) : St :=
  stateAtEntry stSetting { sig [("v", .ref ty, true), ("i", u64, false)] reqs with
    ranges := if range then [("v", .contiguous)] else [] }

/-- `v: &Insn`, and the field of a variant it holds. -/
def payload : Term := .payload (deref "v") "Branch" "c"
def branch : St := on .insn [.rel (.isV (deref "v") false "Branch")]
#guard defined branch payload
#guard derived branch (.rel (ge payload (lit 0)))
#guard !defined (on .insn []) payload

/-- `requires v^.len >= 4, forall k in 0..4: v^[k] <= 3`. -/
def upto (z : Int) : Stated := all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit z))
def four : Stated := .rel (ge (len (deref "v")) (lit 4))
#guard derived (on (.arr u64) [four, upto 3]) (upto 3)
#guard derived (on (.arr u64) [four, upto 3]) (upto 4)
#guard !derived (on (.arr u64) [four, upto 3]) (upto 2)
#guard derived (on (.arr u64) [four]) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))
-- Without the length some element is not there. The clause says nothing of it, and
-- that each read is defined is an obligation of its own [REL-3, REL-4].
#guard derived (on (.arr u64) []) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))
#guard !derived (on (.arr u64) []) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 1)))
def owed (reqs : List Stated) (top : Int) (i : Term) : Bool :=
  (on (.arr u64) reqs).WellFormed && ObligationProblem.derives (on (.arr u64) reqs)
    (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := lit top }] (.index (deref "v") i))
#guard owed [four] 4 (n "k") && !owed [four] 5 (n "k") && !owed [] 4 (n "k")

/-- The length is known from the requirement alone. A read of it under a
binder that it does not name is that same read. -/
def below (i : Term) (guards : List Rel := []) (top : Int := 4) : Stated :=
  all "k" (lit top) (lt i (len (deref "v"))) guards
#guard derived (on (.arr u64) [four]) (below (n "k"))
#guard !derived (on (.arr u64) [four]) (below (n "k") [] 5)
#guard derived (on (.arr u64) [four]) (below (.add (n "k") (lit 1)) [] 3)
#guard !derived (on (.arr u64) [four]) (below (.add (n "k") (lit 1)))
def nonneg (i : Term) (guards : List Rel := []) (top : Int := 4) : Stated :=
  all "k" (lit top) (ge (.index (deref "v") i) (lit 0)) guards
#guard derived (on (.arr u64) [four]) (nonneg (.add (n "k") (lit 1)) [] 3)
#guard derived (on (.arr u64) [four]) (nonneg (.add (n "k") (lit 1))) && !owed [four] 4 (.add (n "k") (lit 1))
#guard derived (on (.arr u64) [four]) (nonneg (n "k") [lt (n "k") (lit 4)] 9)
#guard derived (on (.arr u64) [four]) (nonneg (n "k") [lt (n "k") (lit 5)] 9)

/-- `forall j in 0..4, i in 0..j: v^[i] <= v^[j]`, or the converse. -/
def sorted (converse := false) : Stated :=
  let a := Term.index (deref "v") (n "i")
  let b := Term.index (deref "v") (n "j")
  .range { name := "all", binders := [{ var := "j", lo := lit 0, hi := lit 4 }, { var := "i", lo := lit 0, hi := n "j" }],
           guards := [], concl := [if converse then le b a else le a b] }
#guard derived (on (.arr u64) [four, sorted]) sorted
#guard !derived (on (.arr u64) [four, sorted]) (sorted true)

/-- `forall k in 0..4, h in 0..k: v^[h] <= z`. -/
def below2 (z : Int) : Stated :=
  .range { name := "all", binders := [{ var := "k", lo := lit 0, hi := lit 4 }, { var := "h", lo := lit 0, hi := n "k" }],
           guards := [], concl := [le (.index (deref "v") (n "h")) (lit z)] }
#guard derived (on (.arr u64) [four, upto 3]) (below2 3)
#guard !derived (on (.arr u64) [four, upto 3]) (below2 2)

-- A binder with the reference's name takes it.
#guard !derived (on (.arr u64) [four, upto 3]) (all "v" (lit 4) (le (.index (deref "v") (n "v")) (lit 3)))

-- A read in a guard is defined by the binders alone.
#guard derived (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)])
#guard derived (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)] 5)
#guard !derived (on (.arr u64) [four]) (all "k" (lit 5) (le (.index (deref "v") (n "k")) (lit 8)) [le (.index (deref "v") (n "k")) (lit 9)])

/-- `forall k in 0..4: p^[v^[k]] >= 0`, each `v^[k]` below 8 and `z` elements in `p^`. -/
def nested (z : Int) : St := stateAtEntry stSetting (sig [("v", .ref (.arr u64), true), ("p", .ref (.arr u64), true)]
  [four, .rel (ge (len (deref "p")) (lit z)), all "k" (lit 4) (lt (.index (deref "v") (n "k")) (lit 8))])
def through : Stated := all "k" (lit 4) (ge (.index (deref "p") (.index (deref "v") (n "k"))) (lit 0))
#guard derived (nested 8) through
-- `p^[7]` may not be there, which the obligation that the read is defined refuses.
#guard derived (nested 7) through
#guard !derived (nested 7) (all "k" (lit 4) (ge (.index (deref "p") (.index (deref "v") (n "k"))) (lit 1)))
def throughOwed (z : Int) : Bool := (nested z).WellFormed && ObligationProblem.derives (nested z)
  (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := lit 4 }] (.index (deref "p") (.index (deref "v") (n "k"))))
#guard throughOwed 8 && !throughOwed 7

/-- `entry(q^[k])` after `set q^[i] = 1;`. -/
def entryUpto (z : Int) : Stated :=
  .range { name := "all", binders := [{ var := "k", lo := lit 0, hi := .entry (len (deref "q")) }], guards := [],
           concl := [le (.entry (.index (deref "q") (n "k"))) (lit z)] }
#guard derived DerivedObligationsTesting.References.st (entryUpto 5)
#guard !derived DerivedObligationsTesting.References.st (entryUpto 4)

end Parameter

/-! ## A reference a loop binds again

At the loop's head the reference refers to a place the header knows by its shape
alone, so a call through it may have changed that part of any element. -/

namespace Rebound

/-- `let r = &ws[i]; loop { bump(p: r); set r = &ws[m]; }` at the loop's head, whose
header finds `r` at the locations `ls`, and whose invariants say `ws[j].lo == 6`
and `z.lo == 6`. -/
def looped (ls : List HeaderLoc) : St := header stSetting (fun _ _ => true) ((stateAtEntry stSetting
    (sig [("ws", .arr .pair, false), ("z", .pair, false), ("i", u64, false), ("j", u64, false)]
      (Element.known ++ [.rel (eq (lo (n "z")) (lit 6)), .rel (eq (hi (n "z")) (lit 8))]))).applyAll
    [.read "vi" "i" [], .form "re" "ws" [.index "vi"] (.ref .pair) none, .declare "r" "r" "re" "r0"])
  { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] }), ("z", { path := [.field "lo"] })],
    summaries := [("r", ls)],
    invariants := [.rel "element" (eq (lo (at_ "ws" "j")) (lit 6)), .rel "z" (eq (lo (n "z")) (lit 6))] }
/-- `bump(p: r);`, which writes `p^.lo` alone. -/
def called (ls : List HeaderLoc) : St :=
  callContinuation stSetting ((looped ls).applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)
def element : HeaderLoc := { root := "ws", steps := [.place (.index "*")] }
#guard derived (looped [element]) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard derived (called [element]) (.rel (eq (len (n "ws")) (lit 9)))
#guard derived (called [element]) (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard derived (called [element]) (.rel (eq (lo (n "z")) (lit 6)))
#guard !derived (called [element]) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))

/-- The loop binds `r` to `&z` too. -/
def either : List HeaderLoc := [element, { root := "z", steps := [] }]
#guard derived (looped either) (.rel (eq (lo (n "z")) (lit 6)))
#guard derived (called either) (.rel (eq (len (n "ws")) (lit 9)))
#guard derived (called either) (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard derived (called either) (.rel (eq (hi (n "z")) (lit 8)))
#guard !derived (called either) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard !derived (called either) (.rel (eq (lo (n "z")) (lit 6)))

/-- A header that knows only that `r` lies somewhere in `ws`. -/
def somewhere : List HeaderLoc := [{ root := "ws", steps := [], cover := true }]
#guard derived (called somewhere) (.rel (eq (lo (n "z")) (lit 6)))
#guard !derived (called somewhere) (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard !derived (called somewhere) (.rel (eq (len (n "ws")) (lit 9)))

end Rebound

/-! ## A reference to a run of elements

The elements a range reference leads to lie where its endpoints say, so a write
or a call through it leaves the elements at every other offset and the length. -/

namespace Run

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
abbrev within (tc : TypeCells T) : StateSetting := { stSetting with rangeCells := some tc }
abbrev runs : StateSetting := within cells

def entered (params : List (String × T × Bool)) (reqs : List Stated) (tc : TypeCells T := cells) : State (within tc) :=
  stateAtEntry (within tc)
  { fn := "f", params, contract := { params := params.map (·.1), result := "result", requires := reqs, ensures := [] },
    ctx := {} }
/-- `let s = &xs[2..5];`, each element of `xs` at most 5. -/
def cut : State runs := (entered [("xs", .arr u64, false), ("k", u64, false)]
    [.rel (eq (len (n "xs")) (lit 9)), all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5)), .rel (lt (n "k") (lit 2))]).applyAll
  [.read "vk" "k" [], .lit "one" (u 1) u64, .lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64,
   .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3), .declare "s" "s" "rs" "s0"]
def element (z : Int) : Term := .index (n "xs") (lit z)
#guard derived cut (.rel (le (element 1) (lit 5)))

/-- What stays known where the elements `inside` may have changed: the bound of
each other element, and the length. -/
def outside (st : State runs) (inside : List Int) : Bool :=
  derived st (.rel (eq (len (n "xs")) (lit 9))) &&
    (List.range 9).all fun (i : Nat) => derived st (.rel (le (element i) (lit 5))) == !inside.contains (i : Int)

/-- `set s^[k] = 1;`. The element written is the third or the fourth, and 1. -/
def written : State runs := cut.applyAll [.through "rs" [.index "vk"] (.value "one") "xs1"]
#guard outside written []
#guard !derived written (.rel (le (element 3) (lit 1)))
-- That `s` has an element at `k` is no fact of the state, so what is read there
-- is the old integer or the one written.
#guard limit written (.rel (le (.index (n "xs") (.add (lit 2) (n "k"))) (lit 1)))

/-- A call through the reference value `ref`. -/
def through {tc : TypeCells T} (st : State (within tc)) (callee p ref : String) (values : List (String × String) := []) :
    State (within tc) :=
  callContinuation (within tc) st
    { callee, values, refs := [(p, ref)], ctx := { params := [(p, .ref (.arr u64))], written := [p] },
      contract := { params := p :: values.map (·.1), result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }

/-- `setSecond(q: s);`, which may write each element of `s`. -/
def called : State runs := through cut "setSecond" "q" "rs"
#guard outside called [2, 3, 4]
#guard derived called (all "a" (lit 2) (le (at_ "xs" "a") (lit 5)))
#guard !derived called (all "a" (lit 3) (le (at_ "xs" "a") (lit 5)))

/-- `setAt(p: s, i: 1);`, whose row names the element at `i`. -/
def named : State runs := through cut "setAt" "p" "rs" [("i", "one")]
#guard outside named [3]

/-- `let t = &s[1..3]; setSecond(q: t);`, elements 3 and 4 of `xs`. -/
def sliced : State runs := through (cut.applyAll [.lit "three" (u 3) u64,
  .slice "rt" "tn" "rs" .contiguous "one" "three" (.ref (.arr u64)) (lit 2)]) "setSecond" "q" "rt"
#guard outside sliced [3, 4]

/-- `let s = &rows[i][2..5]; setSecond(q: s);`. -/
def row (x : String) (z : Int) : Term := .index (at_ "rows" x) (lit z)
def nestedRows (tc : TypeCells T := cells) (apart : Bool := true) : State (within tc) := through ((entered (tc := tc) [("rows", .arr (.arr u64), false), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (n "rows"))), .rel (lt (n "j") (len (n "rows"))),
     .rel (if apart then .cmp .ne (n "i") (n "j") else le (n "i") (n "j")),
     .rel (eq (len (at_ "rows" "i")) (lit 9)), .rel (eq (len (at_ "rows" "j")) (lit 9)),
     .rel (eq (row "i" 1) (lit 5)), .rel (eq (row "i" 3) (lit 5)), .rel (eq (row "j" 3) (lit 5))]).applyAll
  [.read "vi" "i" [], .lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64,
   .formRange "rs" "rn" "rows" [.index "vi"] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3)])
  "setSecond" "q" "rs"
#guard derived nestedRows (.rel (eq (row "i" 1) (lit 5)))
#guard derived nestedRows (.rel (eq (row "j" 3) (lit 5)))
#guard derived nestedRows (.rel (eq (len (at_ "rows" "i")) (lit 9)))
#guard !derived nestedRows (.rel (eq (row "i" 3) (lit 5)))
#guard !derived (nestedRows (apart := false)) (.rel (eq (row "j" 3) (lit 5)))
/-- `rows` is a container whose offsets are not its slots, as a ring's are not.
The borrow selected the row at the offset `i` there, and another offset of the
same ring has another slot, so the other row stays. -/
def ringRows : TypeCells T := { cells with
  rangeKind := fun t => match t with
    | .arr (.arr _) => none
    | t => cells.rangeKind t }
#guard derived (nestedRows ringRows) (.rel (eq (row "j" 3) (lit 5)))
#guard !derived (nestedRows ringRows (apart := false)) (.rel (eq (row "j" 3) (lit 5)))
#guard derived (nestedRows ringRows) (.rel (eq (row "i" 1) (lit 5)))
#guard !derived (nestedRows ringRows) (.rel (eq (row "i" 3) (lit 5)))

/-- `let s = &xs.page(1);`, the segment 1 or the whole of `xs`, whose pages have
four elements, and `set s^[0] = 9;`. -/
def captured (sel : Capture) (count : Int) : State (within { cells with pageSize := fun _ => 4 }) :=
  (entered [("xs", .arr u64, false)] [.rel (eq (len (n "xs")) (lit 9)), all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5))]
    { cells with pageSize := fun _ => 4 }).applyAll
  [.lit "zero" (u 0) u64, .lit "one" (u 1) u64, .lit "nine" (u 9) u64,
   .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) sel (lit count), .through "rs" [.index "zero"] (.value "nine") "xs1"]
-- The state does not say at which offsets the elements of a page, a segment or
-- the whole storage lie, so a write through one may have changed any element,
-- one before the page among them, and leaves the length.
#guard [captured (.page "one") 4, captured (.segment "one") 4, captured .all 9].all fun st =>
  derived st (.rel (eq (len (n "xs")) (lit 9))) && derived st (.rel (le (element 1) (lit 9))) &&
    !derived st (.rel (le (element 4) (lit 5)))
#guard !derived (captured (.page "one") 4) (.rel (le (element 1) (lit 5)))

/-- `let s = &xs.page(0); let t = &xs.page(1); set s^[0] = 3;` and, where
`again`, `set t^[0] = 9;`, for the runs `first` and `second` of `xs`. Two pages,
and two segments, have no element in common [OWN-7, REF-4]. -/
def paired (first second : Capture × Int) (again : Bool) (offset := "zero") :
    State (within { cells with pageSize := fun _ => 4 }) :=
  ((entered [("xs", .arr u64, false)] [.rel (eq (len (n "xs")) (lit 9))] { cells with pageSize := fun _ => 4 }).applyAll
    [.lit "zero" (u 0) u64, .lit "one" (u 1) u64, .lit "three" (u 3) u64, .lit "nine" (u 9) u64,
     .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) first.1 (lit first.2), .declare "s" "s" "rs" "s0",
     .formRange "rt" "tn" "xs" [] (.ref (.arr u64)) second.1 (lit second.2), .declare "t" "t" "rt" "t0",
     .through "rs" [.index "zero"] (.value "three") "xs1"]).applyAll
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
#guard stays (.page "zero", 4) (.page "one", 4)
#guard stays (.segment "zero", 4) (.segment "one", 4)
#guard stays (.interval .contiguous "zero" "one" none, 1) (.interval .contiguous "one" "three" none, 2)
#guard turns (.page "zero", 4) (.page "zero", 4)
#guard turns (.all, 9) (.all, 9)
#guard derived (paired (.all, 9) (.all, 9) true "one") readBack
#guard turns (.all, 9) (.segment "one", 4)
#guard turns (.page "zero", 4) (.interval .contiguous "one" "three" none, 2)

/-- `let s = &xs[2..5]; loop { setSecond(q: s); set s = &xs[a..b]; }` at the loop's
head, whose invariants say `xs[1] <= 5` and `ys[1] <= 5`. -/
def rebound : State runs := (header runs (fun _ _ => true) ((entered [("xs", .arr u64, false), ("ys", .arr u64, false)]
    [.rel (eq (len (n "xs")) (lit 9)), .rel (eq (len (n "ys")) (lit 9))]).applyAll
  [.lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64, .lit "one" (u 1) u64, .lit "zero" (u 0) u64,
   .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3), .declare "s" "s" "rs" "s0"])
  { name := "L", writes := [("xs", { path := [.index "*"] })],
    summaries := [("s", [{ root := "xs", steps := [.run .range], mode := some .contiguous }])],
    invariants := [.rel "x" (le (element 1) (lit 5)), .rel "y" (le (.index (n "ys") (lit 1)) (lit 5))] }).applyAll
  [.read "vs" "s" []]
#guard derived rebound (.rel (le (element 1) (lit 5)))
/-- The call, and `set s^[0] = 1;`. -/
def reboundAfter : List (State runs) :=
  [through rebound "setSecond" "q" "vs", rebound.applyAll [.through "vs" [.index "zero"] (.value "one") "xs1"]]
#guard reboundAfter.all (derived · (.rel (eq (len (n "xs")) (lit 9))))
#guard reboundAfter.all (derived · (.rel (le (.index (n "ys") (lit 1)) (lit 5))))
#guard reboundAfter.all fun st => st.WellFormed && !derived st (.rel (le (element 1) (lit 5)))

/-- `v: &[u64]`, `requires i < v^.len`. -/
def parameter (reqs : List Rel := [lt (n "i") (len (deref "v"))]) : State runs := stateAtEntry runs
  { fn := "f", params := [("v", .ref (.arr u64), true), ("i", u64, false)], ctx := {}, ranges := [("v", .contiguous)],
    contract := { params := ["v", "i"], result := "result", requires := reqs.map .rel, ensures := [] } }
def item : Term := .index (deref "v") (n "i")
#guard defined parameter item
#guard !defined (parameter []) item
-- Each element has a value under a binder of the length, and none past it.
def each (hi : Term) : Obligation := .scopedDefined .localInvariant 0 [{ var := "a", lo := lit 0, hi }] (.index (deref "v") (n "a"))
#guard ObligationProblem.derives parameter (each (len (deref "v")))
#guard !ObligationProblem.derives parameter (each (.add (len (deref "v")) (lit 1)))
/-- `setSecond(q: v);`: the element has a value, which is not the one it had. -/
def after (reqs : List Rel) : State runs := through ((parameter reqs).applyAll [.read "rv" "v" []]) "setSecond" "q" "rv"
def below : List Rel := [lt (n "i") (len (deref "v")), le item (lit 5)]
#guard defined (after below) item
#guard !derived (after below) (.rel (le item (lit 5)))
-- The entry observation and a second read select the same element [STATE-3].
#guard derived (parameter below) (.rel (le item (lit 5)))
#guard !derived (parameter below) (.rel (le item (lit 4)))
#guard !derived parameter (.rel (le item (lit 5)))

end Run

/-! ## A window a call lengthens [WIN-1, WIN-2, OP-17]

`place_back` writes the slot after the last element and the length, so every
element stays, and a reference to one leads where it led. Where the start of a
ring moves or the container is replaced, nothing is known of its elements. -/

namespace Grown

/-- The windows of `Element` with the operation table's rows, whose results are
the rows' own, and with functions of the source that write a word of a window
or the whole of it. -/
def windows (ring : Bool) : StateSetting :=
  { Element.win (if ring then .ring else .plain) with
    rowOp := (WindowLaws.rows ring).rowOp
    rowRefs := (WindowLaws.rows ring).rowRefs
    rowSlots := (WindowLaws.rows ring).rowSlots
    rowStored := (WindowLaws.rows ring).rowStored
    rowWrites := fun f => match f with
      | "lengthen" => [("w", { path := [], selection := .measure "len" })]
      | "restart" => [("w", { path := [], selection := .measure "head" })]
      | "replace" => [("w", { path := [] })]
      | f => if StateCounter.CallPremisesTesting.ops.contains f then StateCounter.CallPremisesTesting.recordRow f
          else stSetting.rowWrites f }

def items : T := T.arr T.pair
/-- `v[a].lo == 6` for each `a` below `top`. -/
def upTo (top : Term) (guards : List Rel := []) : Stated := all "a" top (eq (lo (at_ "v" "a")) (lit 6)) guards
/-- `let r = &v[i];`, where `n` is the length of `v` and `v[a].lo == 6` for
each `a` below it. -/
def before (ring : Bool) : State (windows ring) := (stateAtEntry (windows ring)
    { fn := "f", ctx := {}
      params := [("v", items, false), ("x", T.pair, false), ("i", u64, false), ("j", u64, false), ("n", u64, false)]
      contract := { params := ["v", "x", "i", "j", "n"], result := "result", ensures := [],
                    requires := [.rel (eq (n "n") (len (n "v"))), .rel (lt (n "i") (n "n")), .rel (lt (n "j") (n "n")),
                      .rel (.cmp .ne (n "i") (n "j")), .rel (eq (hi (at_ "v" "i")) (lit 7)), upTo (len (n "v"))] } }).applyAll
  [.read "vi" "i" [], .form "re" "v" [.index "vi"] (T.ref T.pair) none, .form "rv" "v" [] (T.ref items) none, .read "vx" "x" []]

/-- A call of `f` on `v`, which ensures `post` of its window `w`. -/
def step {ring : Bool} (st : State (windows ring)) (f : String) (post : List Rel := []) : State (windows ring) :=
  let vs := if f == "place_back" then ["v"] else []
  callContinuation (windows ring) st
    { callee := f, values := vs.map (·, "vx"), refs := [("w", "rv")], result := "stepped"
      resultTy := if ["take_back", "take_front"].contains f then T.pair else u64
      ctx := { params := ("w", T.ref items) :: vs.map (·, T.pair), written := ["w"] }
      contract := { params := "w" :: vs, result := "result", requires := [], ensures := post.map fun p => { route := none, body := .rel p } }
      site := "step" }
def length : Term := len (deref "w")
def longer : List Rel := [eq length (.add (.entry length) (lit 1))]
def shorter : List Rel := [eq (.add length (lit 1)) (.entry length)]
/-- `bump(p: r);`, which writes `p^.lo` alone. -/
def bump {ring : Bool} (st : State (windows ring)) : State (windows ring) :=
  callContinuation (windows ring) st
    { callee := "bump", values := [], refs := [("p", "re")], ctx := { params := [("p", T.ref T.pair)], written := ["p"] }
      contract := { params := ["p"], result := "result", requires := [], ensures := [] }
      result := "got", resultTy := u64, site := "call" }

def onBoth (st : (ring : Bool) → State (windows ring)) (g : Stated) : Bool := [false, true].all fun ring => derived (st ring) g
def refused (st : (ring : Bool) → State (windows ring)) (g : Stated) : Bool :=
  [false, true].all fun ring => (st ring).WellFormed && !derived (st ring) g
def other : Stated := .rel (eq (lo (at_ "v" "j")) (lit 6))
def beside : Stated := .rel (eq (hi (at_ "v" "i")) (lit 7))
def own : Stated := .rel (eq (lo (at_ "v" "i")) (lit 6))
/-- What is said of an element only where the new length admits it. -/
def admitted : List Rel := [lt (n "a") (len (n "v"))]
#guard [other, beside, own].all (onBoth before)

/-- `place_back(w: &v, v: x);`. -/
def placed (ring : Bool) : State (windows ring) := step (before ring) "place_back" longer
#guard onBoth placed (.rel (eq (len (n "v")) (.add (n "n") (lit 1))))
#guard onBoth placed (upTo (n "n"))
#guard onBoth placed other && onBoth placed beside
-- The element at the old length is the one placed.
#guard refused placed (upTo (.add (n "n") (lit 1)))
#guard refused placed (.rel (eq (lo (.index (n "v") (n "n"))) (lit 6)))

/-- `lengthen(w: &v);`, which writes the length alone, with or without a
statement of the new one. -/
def lengthened (ring : Bool) : State (windows ring) := step (before ring) "lengthen" longer
def resized (ring : Bool) : State (windows ring) := step (before ring) "lengthen"
#guard onBoth lengthened (upTo (n "n"))
#guard refused lengthened (upTo (.add (n "n") (lit 1)))
#guard onBoth resized (upTo (n "n") admitted)
-- An element that is no longer there is one the clause says nothing of [REL-3].
#guard onBoth resized (upTo (n "n")) && refused resized other
#guard refused resized (all "a" (n "n") (eq (lo (at_ "v" "a")) (lit 5)))
#guard refused resized (upTo (len (n "v")))

-- `bump(p: r);` after either.
#guard onBoth (bump <| placed ·) other && onBoth (bump <| lengthened ·) other
#guard onBoth (bump <| placed ·) beside && onBoth (bump <| lengthened ·) beside
#guard refused (bump <| placed ·) own && refused (bump <| lengthened ·) own

/-- `take_back(w: &v);`, which leaves each element but the last. -/
def taken (ring : Bool) : State (windows ring) := step (before ring) "take_back" shorter
#guard onBoth taken (upTo (len (n "v")))
#guard onBoth taken (upTo (n "n")) && refused taken (all "a" (n "n") (eq (lo (at_ "v" "a")) (lit 5)))
#guard onBoth (fun ring => step (before ring) "take_back") (upTo (.add (n "n") (lit (-1))) admitted)
#guard refused (fun ring => step (before ring) "take_back") (upTo (n "n") admitted)

-- A new start of a ring moves each of its elements, and a container that is
-- replaced holds others.
def moved : List (State (windows true)) :=
  [step (before true) "restart", step (before true) "take_front" shorter, step (before true) "replace" longer]
#guard (moved ++ moved.map bump).all fun st =>
  st.WellFormed && [upTo (n "n") admitted, other, beside].all (!derived st ·)
#guard [step (before false) "replace" longer, bump (step (before false) "replace" longer)].all fun st =>
  st.WellFormed && [upTo (n "n") admitted, other, beside].all (!derived st ·)

/-! ### Two windows of one value -/

def twoRel (ring : Bool) : RelSetting :=
  { (windows ring).toRelSetting with
    field := fun (t : T) f => match t, f with
      | .pair, "inner" => some (0, T.arr u64)
      | .pair, "log" => some (1, T.arr u64)
      | _, _ => none }
/-- `Pair` holds the windows `inner` and `log`. -/
def twoWindows (ring : Bool) : StateSetting :=
  { windows ring with
    toRelSetting := twoRel ring
    partSteps := fun (t : T) => match t with
      | .pair => [(.field "inner", T.arr u64), (.field "log", T.arr u64)]
      | _ => []
    theoryContra := ObligationProblem.contra (twoRel ring)
    theorySup := ObligationProblem.sup (twoRel ring) }
def inner : Term := .field (n "s") "inner"
def log : Term := .field (n "s") "log"
def filled (w : Term) (top : Term) (z : Int) (guards : List Rel := []) : Stated :=
  all "a" top (eq (.index w (n "a")) (lit z)) guards
/-- `s.inner` holds `n` fives and `s.log` holds `m` sevens. -/
def both (ring : Bool) : State (twoWindows ring) := (stateAtEntry (twoWindows ring)
    { fn := "f", ctx := {}, params := [("s", T.pair, false), ("n", u64, false), ("m", u64, false)]
      contract := { params := ["s", "n", "m"], result := "result", ensures := [],
                    requires := [.rel (eq (n "n") (len inner)), .rel (eq (n "m") (len log)),
                      filled inner (len inner) 5, filled log (len log) 7] } }).applyAll
  [.form "ri" "s" [.field "inner"] (T.ref (T.arr u64)) none, .form "rl" "s" [.field "log"] (T.ref (T.arr u64)) none,
   .form "rs" "s" [] (T.ref T.pair) none, .lit "forty" (u 40) u64]
/-- `append(dst: &s.inner, src: &s.log);`, which moves the elements of `log`. -/
def appended (ring : Bool) : State (twoWindows ring) := callContinuation (twoWindows ring) (both ring)
  { callee := "append", values := [], refs := [("dst", "ri"), ("src", "rl")], result := "got", resultTy := u64, site := "call"
    ctx := { params := [("dst", T.ref (T.arr u64)), ("src", T.ref (T.arr u64))], written := ["dst", "src"] }
    contract := { params := ["dst", "src"], result := "result", requires := []
                  ensures := [{ route := none, body := .rel (eq (len (deref "dst"))
                    (.add (.entry (len (deref "dst"))) (.entry (len (deref "src"))))) }] } }
#guard [false, true].all fun ring => derived (appended ring) (filled inner (n "n") 5)
#guard [false, true].all fun ring => derived (appended ring) (.rel (eq (len inner) (.add (n "n") (n "m"))))
#guard [false, true].all fun ring => !derived (appended ring) (filled inner (len inner) 5)
#guard [false, true].all fun ring => (appended ring).WellFormed && !derived (appended ring) (filled log (n "m") 7 [lt (n "a") (len log)])

/-- `grow(w: &s, c: 40);` or `grow_paged`, which gives `s.inner` more room. The
effect row writes the whole of `s`, and OP-17's row for the operation says that
each element and the length are the same. -/
def regrow (callee : String) (st : State (twoWindows false)) : State (twoWindows false) := callContinuation (twoWindows false) st
  { callee, values := [("c", "forty")], refs := [("w", "rs")], result := "got", resultTy := u64, site := "call"
    ctx := { params := [("w", T.ref T.pair), ("c", u64)], written := ["w"] }
    contract := { params := ["w", "c"], result := "result", requires := []
                  ensures := [{ route := none, body := .rel (eq (len (.field (deref "w") "inner"))
                    (.entry (len (.field (deref "w") "inner")))) }] } }
#guard derived (both false) (filled inner (n "n") 5)
def growths : List String := ["grow", "grow_paged"]
#guard growths.all fun f => derived (regrow f (both false)) (.rel (eq (len inner) (n "n")))
#guard growths.all fun f => derived (regrow f (both false)) (filled inner (n "n") 5)
#guard growths.all fun f => derived (regrow f (both false)) (filled log (n "m") 7)
#guard growths.all fun f => !derived (regrow f (both false)) (filled inner (n "n") 4)
/-- `s.inner` has room for `m`. -/
def room : Stated := .rel (eq (.measure inner "cap") (n "m"))
def roomy : State (twoWindows false) := (stateAtEntry (twoWindows false)
    { fn := "f", ctx := {}, params := [("s", T.pair, false), ("n", u64, false), ("m", u64, false)]
      contract := { params := ["s", "n", "m"], result := "result", ensures := [],
                    requires := [.rel (eq (n "n") (len inner)), room, filled inner (len inner) 5] } }).applyAll
  [.form "rs" "s" [] (T.ref T.pair) none, .lit "forty" (u 40) u64]
-- The room of before is no fact of after, where the elements' values are.
#guard derived roomy room
#guard growths.all fun f => (regrow f roomy).WellFormed && !derived (regrow f roomy) room
#guard growths.all fun f => derived (regrow f roomy) (filled inner (n "n") 5)
-- A call with the same effect row that is no row of the operation table says
-- nothing of the elements.
#guard !derived (regrow "replace" (both false)) (filled inner (n "n") 5)
/-- `set s.inner[m] = 40;` after the growth, which changes the element at `m` alone. -/
def reset (f : String) : State (twoWindows false) := (regrow f (both false)).applyAll
  [.read "vm" "m" [], .form "re" "s" [.field "inner", .index "vm"] (T.ref u64) none, .through "re" [] (.value "forty") "s9"]
#guard growths.all fun f => derived (reset f) (filled inner (n "n") 5 [.cmp .ne (n "a") (n "m")])
#guard growths.all fun f => (reset f).WellFormed && !derived (reset f) (filled inner (n "n") 5)

end Grown

end KeptFactsTesting
