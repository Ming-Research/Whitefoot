import Fixtures.HeaderFactsTesting
import Fixtures.WindowLaws
import Whitefoot.SecondCaseStatements

/-! Prints the problems of the cases that are not yet derived. Removed before the change
is handed in. The fixtures are copied without their checks, so that one that fails
does not keep these from being printed. -/

syntax "#skip " term : command
macro_rules | `(#skip $_) => `(example : True := trivial)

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
#skip derived st (upto 5)
#skip !derived st (upto 4)
-- `r^` read in the relation itself.
#skip derived joined (.rel (le (deref "r") (lit 4)))
#skip !derived joined (.rel (le (deref "r") (lit 3)))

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
#skip derived st (.rel (eq (lo (deref "r")) (lit 6)))
#skip !derived st (.rel (eq (lo (deref "r")) (lit 7)))
#skip derived st (.rel (le (hi (deref "r")) (lit 8)))
#skip !derived st (.rel (le (hi (deref "r")) (lit 7)))

/-- `bump(p: r);`, which writes `p^.lo` alone. -/
def called : St := callContinuation stSetting (st.applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)
#skip derived called (.rel (eq (hi (n "w")) (lit 7)))
#skip derived called (.rel (eq (hi (n "z")) (lit 8)))
#skip !derived called (.rel (eq (lo (n "w")) (lit 6)))
#skip !derived called (.rel (eq (lo (n "z")) (lit 6)))

/-- `let r = if m < 10 { &w.lo } else { &w.hi }; setSecond(q: r);`: two places
of one root, of which the call changes the one selected. -/
def within : St := callContinuation stSetting
  ((ite ((stateAtEntry stSetting (sig [("m", u64, false)])).applyAll (pairActs ++ [.declare "w" "w" "v" "w0"] ++ small))
    [.form "ra" "w" [.field "lo"] (.ref u64) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "w" [.field "hi"] (.ref u64) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []])
  (call "setSecond" "q" "vr" u64)
#skip derived within (.rel (eq (.field (n "w") "secret") (lit 0)))
#skip !derived within (.rel (eq (lo (n "w")) (lit 6)))
#skip !derived within (.rel (eq (hi (n "w")) (lit 7)))
/-- The same call again. -/
def withinTwice : St := callContinuation stSetting within
  { call "setSecond" "q" "vr" u64 with result := "got2", site := "call2" }
#skip derived withinTwice (.rel (eq (.field (n "w") "secret") (lit 0)))
#skip !derived withinTwice (.rel (eq (lo (n "w")) (lit 6)))

/-- One target of `r` is the referent of a parameter, of which nothing says
that it holds the variant. -/
def variants (reqs : List Stated) : St := ite ((stateAtEntry stSetting
    (sig [("a", .ref .insn, true), ("b", .ref .insn, true), ("m", u64, false)] reqs)).applyAll small)
  [.read "ra" "a" [], .declare "r" "r" "ra" "r1"] [.read "rb" "b" [], .declare "r" "r" "rb" "r2"]
def branches (x : String) : Stated := .rel (.isV (deref x) false "Branch")
#skip derived (variants [branches "a", branches "b"]) (branches "r")
#skip !derived (variants [branches "a"]) (branches "r")
#skip !defined (variants [branches "a"]) (.payload (deref "r") "Branch" "c")

/-- `let r = if m < 10 { a } else { b };`, two reference parameters. -/
def params (ty : T) (reqs : List Rel) : St := ite ((stateAtEntry stSetting
    (sig [("a", .ref ty, true), ("b", .ref ty, true), ("m", u64, false)] (reqs.map .rel))).applyAll small)
  [.read "ra" "a" [], .declare "r" "r" "ra" "r1"] [.read "rb" "b" [], .declare "r" "r" "rb" "r2"]
def numbers : St := params u64 [le (deref "a") (lit 3), le (deref "b") (lit 4)]
#skip derived numbers (.rel (le (deref "r") (lit 4)))
#skip !derived numbers (.rel (le (deref "r") (lit 3)))
def los : List Rel := [eq (lo (deref "a")) (lit 6), eq (lo (deref "b")) (lit 6)]
def pairs : St := params .pair (eq (deref "a") (deref "b") :: los)
#skip derived pairs (.rel (eq (lo (deref "r")) (lit 6)))
#skip !derived pairs (.rel (eq (hi (deref "r")) (lit 6)))
-- Clauses that read `a^.lo` alone say nothing of the whole of `a^`, which is
-- what `r^` reads (#2093).
#skip limit (params .pair los) (.rel (eq (lo (deref "r")) (lit 6)))
#skip !derived (params .pair los) (.rel (eq (hi (deref "r")) (lit 6)))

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
#skip derived once (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip derived once (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip derived once (.rel (eq (len (n "ws")) (lit 9)))
#skip !derived once (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- The same reference passed twice: the second call finds a version later
than the one the reference was formed in. -/
def twice : St := callContinuation stSetting once { call "bump" "p" "re" .pair with result := "got2", site := "call2" }
#skip derived twice (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip derived twice (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip !derived twice (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- `let r = &ws[i]; if m < 10 { set ws[m].hi = 1; } bump(p: r);`: a joined
version lies between the reference's formation and the call. The branch says
that `m` is neither `i` nor `j`. -/
def forked : St := ite ((stateAtEntry stSetting
    (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
      (known ++ [.rel (lt (n "m") (len (n "ws"))), .rel (.cmp .ne (n "m") (n "i")), .rel (.cmp .ne (n "m") (n "j"))]))).applyAll
    ([.read "vi" "i" [], .form "re" "ws" [.index "vi"] (.ref .pair) none] ++ small))
  [.lit "one" (u 1) u64, .write "ws" [.index "vm", .field "hi"] (.value "one") "ws1"] []
#skip derived forked (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
def afterFork : St := callContinuation stSetting forked (call "bump" "p" "re" .pair)
#skip derived afterFork (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip derived afterFork (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip derived afterFork (.rel (eq (len (n "ws")) (lit 9)))
#skip !derived afterFork (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- `let r = &ws[i]; loop invariant ws[j].lo == 6, ws[i].lo == 6 { bump(p: r); }`:
a header version lies between. The second invariant is not kept by the body. -/
def head : St := header stSetting ObligationProblem.derives before
  { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })],
    invariants := [.rel "other" (eq (lo (at_ "ws" "j")) (lit 6)), .rel "own" (eq (lo (at_ "ws" "i")) (lit 6)),
      .rel "field" (eq (hi (at_ "ws" "i")) (lit 7))] }
#skip derived head (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
def inLoop : St := callContinuation stSetting head (call "bump" "p" "re" .pair)
#skip derived inLoop (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip derived inLoop (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip !derived inLoop (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- A loop between the two, whose body changes the place `c` of `ws`. The call
runs on the state at its header. -/
def afterLoop (c : ChangedPlace) : St :=
  callContinuation stSetting (HeaderFactsTesting.headed before [("ws", c)]) (call "bump" "p" "re" .pair)
#skip derived (afterLoop { path := [.index "*", .field "hi"] }) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip !derived (afterLoop { path := [.index "*", .field "hi"] }) (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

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
#skip [HeaderFactsTesting.Windows.Kind.plain, .ring, .paged].all fun k =>
  derived (inWindow k id) element && !derived (inWindow k id) own

/-- The header of a loop that changes the place `c` of `w`, and whose
invariants say, where `known`, that both elements are there and 5. -/
def loop (k : HeaderFactsTesting.Windows.Kind) (c : ChangedPlace) (known : Bool) (st : State (win k)) : State (win k) :=
  header (win k) (fun _ _ => known) st
    { name := "L", writes := [("w", c)],
      invariants := if known then [.rel "i" (inside "w" "i"), .rel "j" (inside "w" "j"),
        .rel "element" (eq (at_ "w" "j") (lit 5)), .rel "own" (eq (at_ "w" "i") (lit 5))] else [] }
def word (m : String) : ChangedPlace := { path := [], word := some m }
#skip derived (inWindow .ring (loop .ring { path := [.index "*"] } true)) element
#skip derived (inWindow .ring (loop .ring (word "head") true) false) element
#skip !derived (inWindow .ring (loop .ring (word "head") true)) element
-- The reference is not followed past a change of the capacity, which a plain
-- window's lookup does not read (#2093).
#skip limit (inWindow .plain (loop .plain (word "cap") false)) element
#skip limit (inWindow .plain (loop .plain (word "cap") false)) length
-- A lookup reads the length only to refuse a subscript.
#skip derived (inWindow .plain (loop .plain (word "len") true)) element
#skip derived (inWindow .ring (loop .ring (word "len") true)) element
#skip !derived (inWindow .plain (loop .plain (word "len") true)) own
#skip !derived (inWindow .ring (loop .ring (word "len") true)) own
#skip !derived (inWindow .plain (loop .plain (word "len") false)) length

/-- `set w = v;`, which gives a ring another start. -/
def replace : List (Act (win .ring)) := [.write "w" [] (.value "vv") "w1"]
def replaced (st : State (win .ring)) : State (win .ring) := st.applyAll replace
#skip derived (inWindow .ring replaced false) element
#skip !derived (inWindow .ring replaced) element
/-- `if m < 10 { set w = v; }`. -/
def replacedOnce (st : State (win .ring)) : State (win .ring) :=
  join (win .ring) "J" st [st.applyAll (.branch "small" true "then" :: replace), st.applyAll [.branch "small" false "else"]]
#skip derived (inWindow .ring replacedOnce false) element
#skip !derived (inWindow .ring replacedOnce) element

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
#skip besideFacts.all (derived (besideLoop pushed))
#skip besideFacts.all (derived (besideLoop (someStart [.field "log"])))
#skip [pushed, someStart [.field "log"]].all fun cs =>
  derived (besideLoop cs false) (at5 "i") && !derived (besideLoop cs) (at5 "i")
-- A change of `s.ws`, or of the start of a ring anywhere in `s`, may leave the
-- reference at the element that has the subscript `j` now.
def replacedInside : List ChangedPlace := [{ path := [.field "ws"] }]
#skip derived (besideLoop (someStart []) false true) (at5 "j")
#skip !derived (besideLoop (someStart []) true true) (at5 "j")
#skip derived (besideLoop replacedInside false true) (at5 "j")
#skip !derived (besideLoop replacedInside true true) (at5 "j")

end Element

/-! ## Reads through a reference parameter -/

namespace Parameter

def on (ty : T) (reqs : List Stated) (range := false) : St :=
  stateAtEntry stSetting { sig [("v", .ref ty, true), ("i", u64, false)] reqs with
    ranges := if range then [("v", .contiguous)] else [] }

/-- `v: &Insn`, and the field of a variant it holds. -/
def payload : Term := .payload (deref "v") "Branch" "c"
def branch : St := on .insn [.rel (.isV (deref "v") false "Branch")]
#skip defined branch payload
#skip derived branch (.rel (ge payload (lit 0)))
#skip !defined (on .insn []) payload

/-- `requires v^.len >= 4, forall k in 0..4: v^[k] <= 3`. -/
def upto (z : Int) : Stated := all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit z))
def four : Stated := .rel (ge (len (deref "v")) (lit 4))
#skip derived (on (.arr u64) [four, upto 3]) (upto 3)
#skip derived (on (.arr u64) [four, upto 3]) (upto 4)
#skip !derived (on (.arr u64) [four, upto 3]) (upto 2)
#skip derived (on (.arr u64) [four]) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))
-- Without the length some element is not there. The clause says nothing of it, and
-- that each read is defined is an obligation of its own [REL-3, REL-4].
#skip derived (on (.arr u64) []) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))
#skip !derived (on (.arr u64) []) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 1)))
def owed (reqs : List Stated) (top : Int) (i : Term) : Bool :=
  (on (.arr u64) reqs).WellFormed && ObligationProblem.derives (on (.arr u64) reqs)
    (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := lit top }] (.index (deref "v") i))
#skip owed [four] 4 (n "k") && !owed [four] 5 (n "k") && !owed [] 4 (n "k")

/-- The length is known from the requirement alone. A read of it under a
binder that it does not name is that same read. -/
def below (i : Term) (guards : List Rel := []) (top : Int := 4) : Stated :=
  all "k" (lit top) (lt i (len (deref "v"))) guards
#skip derived (on (.arr u64) [four]) (below (n "k"))
#skip !derived (on (.arr u64) [four]) (below (n "k") [] 5)
#skip derived (on (.arr u64) [four]) (below (.add (n "k") (lit 1)) [] 3)
#skip !derived (on (.arr u64) [four]) (below (.add (n "k") (lit 1)))
def nonneg (i : Term) (guards : List Rel := []) (top : Int := 4) : Stated :=
  all "k" (lit top) (ge (.index (deref "v") i) (lit 0)) guards
#skip derived (on (.arr u64) [four]) (nonneg (.add (n "k") (lit 1)) [] 3)
#skip derived (on (.arr u64) [four]) (nonneg (.add (n "k") (lit 1))) && !owed [four] 4 (.add (n "k") (lit 1))
#skip derived (on (.arr u64) [four]) (nonneg (n "k") [lt (n "k") (lit 4)] 9)
#skip derived (on (.arr u64) [four]) (nonneg (n "k") [lt (n "k") (lit 5)] 9)

/-- `forall j in 0..4, i in 0..j: v^[i] <= v^[j]`, or the converse. -/
def sorted (converse := false) : Stated :=
  let a := Term.index (deref "v") (n "i")
  let b := Term.index (deref "v") (n "j")
  .range { name := "all", binders := [{ var := "j", lo := lit 0, hi := lit 4 }, { var := "i", lo := lit 0, hi := n "j" }],
           guards := [], concl := [if converse then le b a else le a b] }
#skip derived (on (.arr u64) [four, sorted]) sorted
#skip !derived (on (.arr u64) [four, sorted]) (sorted true)

/-- `forall k in 0..4, h in 0..k: v^[h] <= z`. No read has the subscript `k`, so
no instance of what is known of `v^[h]` under both variables is formed [DER-1]: it is known at the goal's own values. -/
def below2 (z : Int) : Stated :=
  .range { name := "all", binders := [{ var := "k", lo := lit 0, hi := lit 4 }, { var := "h", lo := lit 0, hi := n "k" }],
           guards := [], concl := [le (.index (deref "v") (n "h")) (lit z)] }
#skip derived (on (.arr u64) [four, upto 3]) (below2 3)
#skip !derived (on (.arr u64) [four, upto 3]) (below2 2)

-- A binder with the reference's name takes it.
#skip !derived (on (.arr u64) [four, upto 3]) (all "v" (lit 4) (le (.index (deref "v") (n "v")) (lit 3)))

-- A read in a guard is defined by the binders alone.
#skip derived (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)])
#skip derived (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)] 5)
#skip !derived (on (.arr u64) [four]) (all "k" (lit 5) (le (.index (deref "v") (n "k")) (lit 8)) [le (.index (deref "v") (n "k")) (lit 9)])

/-- `forall k in 0..4: p^[v^[k]] >= 0`, each `v^[k]` below 8 and `z` elements in `p^`. -/
def nested (z : Int) : St := stateAtEntry stSetting (sig [("v", .ref (.arr u64), true), ("p", .ref (.arr u64), true)]
  [four, .rel (ge (len (deref "p")) (lit z)), all "k" (lit 4) (lt (.index (deref "v") (n "k")) (lit 8))])
def through : Stated := all "k" (lit 4) (ge (.index (deref "p") (.index (deref "v") (n "k"))) (lit 0))
#skip derived (nested 8) through
-- `p^[7]` may not be there, which the obligation that the read is defined refuses.
#skip derived (nested 7) through
#skip !derived (nested 7) (all "k" (lit 4) (ge (.index (deref "p") (.index (deref "v") (n "k"))) (lit 1)))
def throughOwed (z : Int) : Bool := (nested z).WellFormed && ObligationProblem.derives (nested z)
  (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := lit 4 }] (.index (deref "p") (.index (deref "v") (n "k"))))
#skip throughOwed 8 && !throughOwed 7

/-- `entry(q^[k])` after `set q^[i] = 1;`. -/
def entryUpto (z : Int) : Stated :=
  .range { name := "all", binders := [{ var := "k", lo := lit 0, hi := .entry (len (deref "q")) }], guards := [],
           concl := [le (.entry (.index (deref "q") (n "k"))) (lit z)] }
#skip derived DerivedObligationsTesting.References.st (entryUpto 5)
#skip !derived DerivedObligationsTesting.References.st (entryUpto 4)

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
#skip derived (looped [element]) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip derived (called [element]) (.rel (eq (len (n "ws")) (lit 9)))
#skip derived (called [element]) (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip derived (called [element]) (.rel (eq (lo (n "z")) (lit 6)))
#skip !derived (called [element]) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))

/-- The loop binds `r` to `&z` too. -/
def either : List HeaderLoc := [element, { root := "z", steps := [] }]
#skip derived (looped either) (.rel (eq (lo (n "z")) (lit 6)))
#skip derived (called either) (.rel (eq (len (n "ws")) (lit 9)))
#skip derived (called either) (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip derived (called either) (.rel (eq (hi (n "z")) (lit 8)))
#skip !derived (called either) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#skip !derived (called either) (.rel (eq (lo (n "z")) (lit 6)))

/-- A header that knows only that `r` lies somewhere in `ws`. -/
def somewhere : List HeaderLoc := [{ root := "ws", steps := [], cover := true }]
#skip derived (called somewhere) (.rel (eq (lo (n "z")) (lit 6)))
#skip !derived (called somewhere) (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#skip !derived (called somewhere) (.rel (eq (len (n "ws")) (lit 9)))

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
#skip derived cut (.rel (le (element 1) (lit 5)))

/-- What stays known where the elements `inside` may have changed: the bound of
each other element, and the length. -/
def outside (st : State runs) (inside : List Int) : Bool :=
  derived st (.rel (eq (len (n "xs")) (lit 9))) &&
    (List.range 9).all fun (i : Nat) => derived st (.rel (le (element i) (lit 5))) == !inside.contains (i : Int)

/-- `set s^[k] = 1;`. The element written is the third or the fourth, and 1. -/
def written : State runs := cut.applyAll [.through "rs" [.index "vk"] (.value "one") "xs1"]
#skip outside written []
#skip !derived written (.rel (le (element 3) (lit 1)))
-- That `s` has an element at `k` is no fact of the state, so what is read there
-- is the old integer or the one written.
#skip limit written (.rel (le (.index (n "xs") (.add (lit 2) (n "k"))) (lit 1)))

/-- A call through the reference value `ref`. -/
def through {tc : TypeCells T} (st : State (within tc)) (callee p ref : String) (values : List (String × String) := []) :
    State (within tc) :=
  callContinuation (within tc) st
    { callee, values, refs := [(p, ref)], ctx := { params := [(p, .ref (.arr u64))], written := [p] },
      contract := { params := p :: values.map (·.1), result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }

/-- `setSecond(q: s);`, which may write each element of `s`. -/
def called : State runs := through cut "setSecond" "q" "rs"
#skip outside called [2, 3, 4]
#skip derived called (all "a" (lit 2) (le (at_ "xs" "a") (lit 5)))
#skip !derived called (all "a" (lit 3) (le (at_ "xs" "a") (lit 5)))

/-- `setAt(p: s, i: 1);`, whose row names the element at `i`. -/
def named : State runs := through cut "setAt" "p" "rs" [("i", "one")]
#skip outside named [3]

/-- `let t = &s[1..3]; setSecond(q: t);`, elements 3 and 4 of `xs`. -/
def sliced : State runs := through (cut.applyAll [.lit "three" (u 3) u64,
  .slice "rt" "tn" "rs" .contiguous "one" "three" (.ref (.arr u64)) (lit 2)]) "setSecond" "q" "rt"
#skip outside sliced [3, 4]

/-- `let s = &rows[i][2..5]; setSecond(q: s);`. -/
def row (x : String) (z : Int) : Term := .index (at_ "rows" x) (lit z)
def nestedRows (tc : TypeCells T := cells) : State (within tc) := through ((entered (tc := tc) [("rows", .arr (.arr u64), false), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (n "rows"))), .rel (lt (n "j") (len (n "rows"))), .rel (.cmp .ne (n "i") (n "j")),
     .rel (eq (len (at_ "rows" "i")) (lit 9)), .rel (eq (len (at_ "rows" "j")) (lit 9)),
     .rel (eq (row "i" 1) (lit 5)), .rel (eq (row "i" 3) (lit 5)), .rel (eq (row "j" 3) (lit 5))]).applyAll
  [.read "vi" "i" [], .lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64,
   .formRange "rs" "rn" "rows" [.index "vi"] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3)])
  "setSecond" "q" "rs"
#skip derived nestedRows (.rel (eq (row "i" 1) (lit 5)))
#skip derived nestedRows (.rel (eq (row "j" 3) (lit 5)))
#skip derived nestedRows (.rel (eq (len (at_ "rows" "i")) (lit 9)))
#skip !derived nestedRows (.rel (eq (row "i" 3) (lit 5)))
/-- `rows` is a container whose offsets are not its slots, as a ring's are not.
The call may then have changed the same elements of each row, so the one of
another row is not known to stay. -/
def ringRows : TypeCells T := { cells with
  rangeKind := fun t => match t with
    | .arr (.arr _) => none
    | t => cells.rangeKind t }
#skip limit (nestedRows ringRows) (.rel (eq (row "j" 3) (lit 5)))
#skip derived (nestedRows ringRows) (.rel (eq (row "i" 1) (lit 5)))
#skip !derived (nestedRows ringRows) (.rel (eq (row "i" 3) (lit 5)))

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
#skip [captured (.page "one") 4, captured (.segment "one") 4, captured .all 9].all fun st =>
  derived st (.rel (eq (len (n "xs")) (lit 9))) && derived st (.rel (le (element 1) (lit 9))) &&
    !derived st (.rel (le (element 4) (lit 5)))
#skip limit (captured (.page "one") 4) (.rel (le (element 1) (lit 5)))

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
#skip derived rebound (.rel (le (element 1) (lit 5)))
/-- The call, and `set s^[0] = 1;`. -/
def reboundAfter : List (State runs) :=
  [through rebound "setSecond" "q" "vs", rebound.applyAll [.through "vs" [.index "zero"] (.value "one") "xs1"]]
#skip reboundAfter.all (derived · (.rel (eq (len (n "xs")) (lit 9))))
#skip reboundAfter.all (derived · (.rel (le (.index (n "ys") (lit 1)) (lit 5))))
#skip reboundAfter.all fun st => st.WellFormed && !derived st (.rel (le (element 1) (lit 5)))

/-- `v: &[u64]`, `requires i < v^.len`. -/
def parameter (reqs : List Rel := [lt (n "i") (len (deref "v"))]) : State runs := stateAtEntry runs
  { fn := "f", params := [("v", .ref (.arr u64), true), ("i", u64, false)], ctx := {}, ranges := [("v", .contiguous)],
    contract := { params := ["v", "i"], result := "result", requires := reqs.map .rel, ensures := [] } }
def item : Term := .index (deref "v") (n "i")
#skip defined parameter item
#skip !defined (parameter []) item
-- Each element has a value under a binder of the length, and none past it.
def each (hi : Term) : Obligation := .scopedDefined .localInvariant 0 [{ var := "a", lo := lit 0, hi }] (.index (deref "v") (n "a"))
#skip ObligationProblem.derives parameter (each (len (deref "v")))
#skip !ObligationProblem.derives parameter (each (.add (len (deref "v")) (lit 1)))
/-- `setSecond(q: v);`: the element has a value, which is not the one it had. -/
def after (reqs : List Rel) : State runs := through ((parameter reqs).applyAll [.read "rv" "v" []]) "setSecond" "q" "rv"
def below : List Rel := [lt (n "i") (len (deref "v")), le item (lit 5)]
#skip defined (after below) item
#skip limit (after below) (.rel (le item (lit 5)))
-- The entry observation and a second read select the same element [STATE-3].
#skip derived (parameter below) (.rel (le item (lit 5)))
#skip limit (parameter below) (.rel (le item (lit 4)))
#skip limit parameter (.rel (le item (lit 5)))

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
#skip [other, beside, own].all (onBoth before)

/-- `place_back(w: &v, v: x);`. -/
def placed (ring : Bool) : State (windows ring) := step (before ring) "place_back" longer
#skip onBoth placed (.rel (eq (len (n "v")) (.add (n "n") (lit 1))))
#skip onBoth placed (upTo (n "n"))
#skip onBoth placed other && onBoth placed beside
-- The element at the old length is the one placed.
#skip refused placed (upTo (.add (n "n") (lit 1)))
#skip refused placed (.rel (eq (lo (.index (n "v") (n "n"))) (lit 6)))

/-- `lengthen(w: &v);`, which writes the length alone, with or without a
statement of the new one. -/
def lengthened (ring : Bool) : State (windows ring) := step (before ring) "lengthen" longer
def resized (ring : Bool) : State (windows ring) := step (before ring) "lengthen"
#skip onBoth lengthened (upTo (n "n"))
#skip refused lengthened (upTo (.add (n "n") (lit 1)))
#skip onBoth resized (upTo (n "n") admitted)
-- An element that is no longer there is one the clause says nothing of [REL-3].
#skip onBoth resized (upTo (n "n")) && refused resized other
#skip refused resized (all "a" (n "n") (eq (lo (at_ "v" "a")) (lit 5)))
#skip refused resized (upTo (len (n "v")))

-- `bump(p: r);` after either.
#skip onBoth (bump <| placed ·) other && onBoth (bump <| lengthened ·) other
#skip onBoth (bump <| placed ·) beside && onBoth (bump <| lengthened ·) beside
#skip refused (bump <| placed ·) own && refused (bump <| lengthened ·) own

/-- `take_back(w: &v);`, which leaves each element but the last. -/
def taken (ring : Bool) : State (windows ring) := step (before ring) "take_back" shorter
#skip onBoth taken (upTo (len (n "v")))
#skip onBoth taken (upTo (n "n")) && refused taken (all "a" (n "n") (eq (lo (at_ "v" "a")) (lit 5)))
#skip onBoth (fun ring => step (before ring) "take_back") (upTo (.add (n "n") (lit (-1))) admitted)
#skip refused (fun ring => step (before ring) "take_back") (upTo (n "n") admitted)

-- A new start of a ring moves each of its elements, and a container that is
-- replaced holds others.
def moved : List (State (windows true)) :=
  [step (before true) "restart", step (before true) "take_front" shorter, step (before true) "replace" longer]
#skip (moved ++ moved.map bump).all fun st =>
  st.WellFormed && [upTo (n "n") admitted, other, beside].all (!derived st ·)
#skip [step (before false) "replace" longer, bump (step (before false) "replace" longer)].all fun st =>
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
#skip [false, true].all fun ring => derived (appended ring) (filled inner (n "n") 5)
#skip [false, true].all fun ring => derived (appended ring) (.rel (eq (len inner) (.add (n "n") (n "m"))))
#skip [false, true].all fun ring => !derived (appended ring) (filled inner (len inner) 5)
#skip [false, true].all fun ring => (appended ring).WellFormed && !derived (appended ring) (filled log (n "m") 7 [lt (n "a") (len log)])

/-- `grow(w: &s, c: 40);`, which gives `s` storage of its own. Its row writes
the whole of `s`, and says of the elements only that they are the same ones, of
which the translation has nothing. -/
def regrown : State (twoWindows false) := callContinuation (twoWindows false) (both false)
  { callee := "grow", values := [("c", "forty")], refs := [("w", "rs")], result := "got", resultTy := u64, site := "call"
    ctx := { params := [("w", T.ref T.pair), ("c", u64)], written := ["w"] }
    contract := { params := ["w", "c"], result := "result", requires := []
                  ensures := [{ route := none, body := .rel (eq (len (.field (deref "w") "inner"))
                    (.entry (len (.field (deref "w") "inner")))) }] } }
#skip derived (both false) (filled inner (n "n") 5)
#skip derived regrown (.rel (eq (len inner) (n "n")))
#skip limit regrown (filled inner (n "n") 5)
#skip !derived regrown (filled inner (n "n") 4)

end Grown

end KeptFactsTesting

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
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite derived limit)
open KeptFactsTesting (defined call)

def is (t : Term) (z : Int) : Stated := .rel (eq t (lit z))
/-- Whether each element a clause's conclusions read is defined at each tuple of its
binders, which is an obligation of its own [REL-4]. -/
def readsDefined {σ : StateSetting} (st : State σ) : Stated → Bool
  | .rel _ => false
  | .range c => st.WellFormed && (c.concl.flatMap Rel.reads).all fun t => match t with
    | .index .. => ObligationProblem.derives st (.scopedDefined .localInvariant 0 c.binders t)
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
#skip derived st (is (lo (deref "r")) 6)
#skip derived st (.rel (le (hi (deref "r")) (lit 8)))
#skip !derived st (.rel (le (hi (deref "r")) (lit 7)))
def hiI : Stated := is (hi (at_ "ws" "i")) 7
def hiJ : Stated := is (hi (at_ "ws" "j")) 8
def loK : Stated := is (lo (at_ "ws" "k")) 6
def length : Stated := is (len (n "ws")) 9
def loI : Stated := is (lo (at_ "ws" "i")) 6
def loJ : Stated := is (lo (at_ "ws" "j")) 6
def kept : List Stated := [hiI, hiJ, loK, length]
def lost : List Stated := [loI, loJ]
#skip derived (bump st) hiI
#skip derived (bump st) hiJ
#skip derived (bump st) loK
#skip derived (bump st) length
#skip !derived (bump st) loI
#skip !derived (bump st) loJ
#skip !derived (bump st) (is (lo (deref "r")) 6)
#skip derived (bump st) (.rel (le (hi (deref "r")) (lit 8)))
#skip !derived (bump st) (.rel (le (hi (deref "r")) (lit 7)))
/-- The same call again. -/
def twice : St := callContinuation stSetting (bump st) (again (call "bump" "p" "vr" .pair))
#skip kept.all (derived twice)
#skip lost.all (!derived twice ·)

/-- On the edge where `m >= 10` the call changed `ws[j]` alone. -/
def edge (on : Bool) : St := (bump st).applyAll [.branch "small" on "later"]
#skip derived (edge false) loI
#skip !derived (edge false) loJ
#skip derived (edge true) loJ
#skip !derived (edge true) loI

/-- `set r^.lo = 1;`. -/
def written : St := st.applyAll [.through "vr" [.field "lo"] (.value "one") "wsw"]
#skip derived written hiI
#skip derived written hiJ
#skip derived written loK
#skip derived written length
#skip !derived written loI
#skip derived written (.rel (le (lo (at_ "ws" "i")) (lit 6)))
#skip !derived written (is (lo (deref "r")) 6)
#skip derived written (is (lo (deref "r")) 1)
#skip !derived written (.rel (le (lo (deref "r")) (lit 0)))
-- and a call after it.
#skip derived (bump written) loK
#skip derived (bump written) hiI

/-! Each arm changes `ws` before it forms its reference, so the two targets are
formed in two versions. -/

def set_ (x v ver : String) : Act stSetting := .write "ws" [.index x, .field "hi"] (.value v) ver
/-- `if m < 10 { set ws[d].hi = 1; r = &ws[i]; } else { r = &ws[j]; }`. -/
def oneArm : St := choice [set_ "vd" "one" "ws1"] []
#skip kept.all (derived oneArm)
/-- `let c = r^.lo;`. -/
def copied : St := oneArm.applyAll [.readThrough "vc" "vr" [.field "lo"], .declare "c" "c" "vc" "c0"]
#skip derived copied (is (n "c") 6)
#skip !derived copied (.rel (le (n "c") (lit 5)))
#skip derived (bump oneArm) hiI
#skip derived (bump oneArm) hiJ
#skip derived (bump oneArm) loK
#skip derived (bump oneArm) length
#skip !derived (bump oneArm) loI
#skip !derived (bump oneArm) loJ
/-- `if m < 10 { set ws[d].hi = 1; r = &ws[i]; } else { set ws[d].hi = 2; r = &ws[j]; }`. -/
def bothArms : St := choice [set_ "vd" "one" "ws1"] [set_ "vd" "two" "ws2"]
#skip kept.all (derived bothArms)
#skip derived (bump bothArms) hiI
#skip derived (bump bothArms) loK
#skip derived (bump bothArms) length
#skip !derived (bump bothArms) loI

/-- `if m < 10 { bump(p: &ws[i]); }`, then `bump(p: &ws[j]);`, both formed before. -/
def inArm : St :=
  let fork := fork.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none, .form "rj" "ws" [.index "vj"] (.ref .pair) none]
  let st := join stSetting "J" fork
    [callContinuation stSetting (fork.applyAll [.branch "small" true "then"]) (call "bump" "p" "ri" .pair),
     fork.applyAll [.branch "small" false "else"]]
  callContinuation stSetting st (again (call "bump" "p" "rj" .pair))
#skip [hiI, loK].all (derived inArm)
#skip !derived inArm loJ

/-- A loop that calls `bump(p: r)`, `r` chosen before it: a call in its body. -/
def loop : St := bump (header stSetting (fun _ _ => false) st { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })] })
#skip derived loop hiI
#skip derived loop hiJ
#skip derived loop length
#skip !derived loop loK
#skip lost.all (!derived loop ·)

/-! ### Range facts over what a call leaves -/

def every (f : Term → Term) (z : Int) (guards : List Rel := []) : Stated :=
  all "a" (len (n "ws")) (le (f (at_ "ws" "a")) (lit z)) guards
def ranged : St := (stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))), every lo 5, every hi 5])).applyAll
  (small ++ [.read "vi" "i" [], .read "vj" "j" []])
def one : St := callContinuation stSetting (ranged.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none]) (call "bump" "p" "ri" .pair)
def other (x : String) : Rel := .cmp .ne (n "a") (n x)
#skip derived one (every hi 5)
#skip !derived one (every hi 4)
#skip !derived one (every lo 5)
#skip derived one (every lo 5 [other "i"])
#skip !derived one (every lo 4 [other "i"])
def either : St := bump ((ite ranged (to "i") (to "j")).applyAll [.read "vr" "r" []])
#skip derived either (every hi 5)
#skip !derived either (every hi 4)
#skip !derived either (every lo 5)
#skip derived either (every lo 5 [other "i", other "j"])
#skip !derived either (every lo 5 [other "i"])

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
#skip derived ticked hiI
#skip derived ticked loK
#skip derived ticked length
#skip derived ticked loJ
#skip !derived ticked loI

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
#skip derived two hiI
#skip derived two hiJ
#skip derived two loK
#skip derived two length
#skip !derived two loI
#skip !derived two loJ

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
#skip reads plain 6 8 && copies plain 6 8 && tight plain 6 8
/-- `set w.lo = 1;` after the choice, and `set w.hi = 1;` in the first arm. -/
def direct : St := plain.applyAll [set_ "w" "lo" "one" "w1"]
#skip reads direct 6 8 && copies direct 6 8 && tight direct 6 8
def oneArm : St := pick [set_ "w" "hi" "one" "w1"] []
#skip reads oneArm 6 8 && copies oneArm 6 8 && tight oneArm 6 8

/-- `set r^.secret = 1;`. -/
def beside : St := plain.applyAll [.through "vr" [.field "secret"] (.value "one") "g1"]
#skip reads beside 6 8
#skip copies beside 6 8
#skip tight beside 6 8
/-- `set r^.lo = 1;`. -/
def written : St := plain.applyAll [.through "vr" [.field "lo"] (.value "one") "g1"]
#skip reads written 1 8
#skip derived (copy written "hi") (atMost (n "c") 8)
#skip derived (copy written "lo") (atMost (n "c") 1)
#skip tight written 1 8
/-- `bump(p: r);`. -/
def called : St := callContinuation stSetting plain (call "bump" "p" "vr" .pair)
#skip derived called (atMost (hi (deref "r")) 8)
#skip derived (copy called "hi") (atMost (n "c") 8)
#skip !derived called (atMost (hi (deref "r")) 7)
#skip !derived called (atMost (lo (deref "r")) 6)

/-- Each arm writes the root it chooses, or the other one. -/
def ownRoots : St := pick [set_ "w" "hi" "one" "w1"] [set_ "z" "hi" "two" "z1"]
#skip reads ownRoots 6 2
#skip copies ownRoots 6 2
#skip tight ownRoots 6 2
def otherRoots : St := pick [set_ "z" "hi" "one" "z1"] [set_ "w" "hi" "two" "w1"]
#skip reads otherRoots 6 8
#skip copies otherRoots 6 8
#skip tight otherRoots 6 8

/-- `set r^.lo = 1; if m < 10 { .. }`: in the arm `r` leads to `w`. -/
def edge : St := written.applyAll [.branch "small" true "later"]
#skip derived edge (is (lo (n "z")) 6)
#skip derived edge (is (lo (n "w")) 1)
#skip derived edge (atMost (hi (deref "r")) 7)
#skip !derived edge (atMost (hi (deref "r")) 6)

/-- `bump(p: r);` where the arm that forms a target wrote a sibling field of it. -/
def armCall (x : String) : St := callContinuation stSetting (pick [set_ x "secret" "one" "g1"] []) (call "bump" "p" "vr" .pair)
#skip derived (armCall "w") (is (hi (n "w")) 7)
#skip derived (armCall "z") (is (hi (n "z")) 8)
#skip derived (armCall "w") (is (hi (n "z")) 8) && derived (armCall "z") (is (hi (n "w")) 7)
#skip !derived (armCall "w") (is (lo (n "w")) 6) && !derived (armCall "z") (is (lo (n "z")) 6)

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
#skip derived st (is (lo (deref "r")) 6)
#skip derived st (.rel (le (hi (deref "r")) (lit 9)))
#skip !derived st (.rel (le (hi (deref "r")) (lit 8)))
def called : St := callContinuation stSetting st (call "bump" "p" "vr" .pair)
#skip [("a", 7), ("b", 8), ("e", 9)].all fun x => derived called (is (hi (n x.1)) x.2)
#skip ["a", "b", "e"].all fun x => !derived called (is (lo (n x)) 6)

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
#skip derived (set before) (is (cell "a" "c") 6)
#skip derived (set before) (is (cell "d" "b") 7)
#skip derived (set before) (is (len (n "rows")) 8)
#skip derived (set before) (is (len (at_ "rows" "a")) 9)
#skip !derived (set before) (is (cell "a" "b") 5)
/-- `set rows[d][b] = 1;` between. -/
def cellSet : St := before.applyAll [.write "rows" [.index "vd", .index "vb"] (.value "one") "rows1"]
#skip derived (set cellSet) (is (cell "a" "c") 6)
#skip derived (set cellSet) (is (cell "d" "b") 1)
#skip !derived (set cellSet) (is (cell "a" "b") 5)
/-- `set rows[d] = w;` between: another row, so `r` still leads to `rows[a][b]`.
That `a` and `d` differ is derived, and where a path leads is found from the
versions' places alone (`leadsPast`), so the places after it are not kept. -/
def rowSet : St := before.applyAll [.write "rows" [.index "vd"] (.value "vw") "rows1"]
#skip derived rowSet (is (cell "a" "c") 6)
#skip limit (set rowSet) (is (cell "a" "c") 6)
#skip limit (set rowSet) (is (len (n "rows")) 8)
#skip limit (set rowSet) (is (len (at_ "rows" "a")) 9)
#skip !derived (set rowSet) (is (cell "a" "b") 5)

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
#skip [once, twice].all fun st => derived st (branch (n "e"))
#skip [once, twice].all fun st => derived st (is (bc (n "e")) 4)
#skip [once, twice].all fun st => !derived st (is (bt (n "e")) 3)

/-- `let r = if m < 10 { &e } else { &g };`, both holding `Branch`. -/
def choice (g : String) : St := (ite ((stateAtEntry stSetting (sig [("e", .insn, false), ("g", .insn, false), ("m", u64, false)]
    [branch (n "e"), .rel (.isV (n "g") false g), .rel (le (bc (n "e")) (lit 3)), .rel (le (bc (n "g")) (lit 4))])).applyAll small)
  [.form "ra" "e" [] (.ref .insn) none, .declare "r" "r" "ra" "r1"]
  [.form "rb" "g" [] (.ref .insn) none, .declare "r" "r" "rb" "r2"])
#skip derived (choice "Branch") (branch (deref "r"))
#skip derived (choice "Branch") (.rel (le (bc (deref "r")) (lit 4)))
#skip !derived (choice "Branch") (.rel (le (bc (deref "r")) (lit 3)))
#skip !derived (choice "Jump") (branch (deref "r"))

/-- `ops: &Array<Insn>`: a field of the variant an element holds. -/
def item (x : String) : Term := .index (deref "ops") (n x)
def ops (reqs : List Stated) : St :=
  stateAtEntry stSetting (sig [("ops", .ref (.arr .insn), true), ("i", u64, false), ("v", .ref .insn, true)] reqs)
def bound : Stated := .rel (lt (n "i") (len (deref "ops")))
#skip defined (ops [bound, branch (item "i")]) (bc (item "i"))
#skip !defined (ops [bound]) (bc (item "i"))
#skip !defined (ops [bound, .rel (.isV (item "i") false "Jump")]) (bc (item "i"))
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
#skip (follows false).all fun x => derived (array false x.1) x.2
#skip (follows true)[0]?.any fun x => derived (array true x.1) x.2
#skip (follows true)[1]?.any fun x => derived (array true x.1) x.2
#skip (follows true)[2]?.any fun x => derived (array true x.1) x.2
#skip (follows true)[3]?.any fun x => derived (array true x.1) x.2
#skip (follows true)[4]?.any fun x => derived (array true x.1) x.2
#skip (follows true)[5]?.any fun x => derived (array true x.1) x.2
#skip [false, true].all fun r => !derived (array r [clause r 9]) (clause r 8) && !derived (array r [clause r 9]) (clause r 9 []) &&
  !derived (array r [under r, branch (el r "i"), clause r 9]) (.rel (le (bc (el r "i")) (lit 8))) && !derived (array r [under r, branches r]) (.rel (ge (bc (el r "i")) (lit 1)))

/-- `match v^ { .. }`, whose arm says which variant `v^` holds. -/
def matched (reqs : List Stated) (arm : Nat) : St := (ops reqs).applyAll
  [.read "rv" "v" [], .readThrough "vv" "rv" [], .arm "vv" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
def notHalt : Stated := .rel (.isV (deref "v") true "Halt")
#skip derived (matched [notHalt] 1) (branch (deref "v"))
#skip defined (matched [notHalt] 1) (bc (deref "v")) && derived (matched [notHalt] 1) (.rel (ge (bc (deref "v")) (lit 0)))
#skip !defined (matched [notHalt] 0) (bc (deref "v")) && !derived (matched [notHalt] 0) (.rel (ge (bc (deref "v")) (lit 0)))
/-- The same where only the function's effect row, `reads(v)`, names `v^` [STATE-6]. -/
def reading : StateSetting := { stSetting with rowPaths := fun _ x => if x == "v" then [{ path := [] }] else [] }
def armOf (arm : Nat) : State reading := (stateAtEntry reading
    { fn := "f", params := [("v", T.ref .insn, true)], ctx := {}
      contract := { params := ["v"], result := "result", requires := [], ensures := [] } }).applyAll
  [.read "rv" "v" [], .readThrough "vv" "rv" [], .arm "vv" [.variant "Jump", .variant "Branch", .variant "Halt"] arm "arm"]
#skip derived (armOf 1) (branch (deref "v"))
#skip defined (armOf 1) (bc (deref "v"))
#skip !defined (armOf 0) (bc (deref "v"))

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
#skip derived (owned [four (n "v")]) (nonneg (n "v") back)
#skip derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back)
-- A conclusion holds where its reads are defined [REL-3]; that each is defined is
-- an obligation of its own, which a longer range does not meet [REL-4].
#skip readsDefined (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back)
#skip derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back 5)
#skip !readsDefined (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") back 5)
#skip derived (owned [four (n "v")]) (nonneg (n "v") even 2)
-- `2 * k` takes no odd value, so `v[2 * k]` for each `k` is no `v[m]` for each `m`
-- (`moveOf`): what is known of it is known at the goal's own values of `k`.
#skip derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 2)
#skip derived (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 3)
#skip derived (on (.arr u64) []) (nonneg (deref "v") even 3)
#skip !readsDefined (on (.arr u64) [four (deref "v")]) (nonneg (deref "v") even 3)
#skip !derived (on (.arr u64) [four (deref "v")]) (.range { name := "all", binders := [{ var := "k", lo := lit 0, hi := lit 3 }],
  guards := [], concl := [ge (.index (deref "v") even) (lit 1)] })
#skip derived (owned [room (n "v")]) (nonneg (n "v") shift)
#skip derived (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift)
#skip derived (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift 5)
#skip !readsDefined (on (.arr u64) [room (deref "v")]) (nonneg (deref "v") shift 5)
-- `v[k + i - 1]` for each `k` in `lo..hi`.
def before (lo hi : Int) : Stated :=
  .range { name := "before", guards := [], concl := [ge (.index (deref "v") (.sub (.add (n "k") (n "i")) (lit 1))) (lit 0)],
           binders := [{ var := "k", lo := lit lo, hi := lit hi }] }
#skip derived (on (.arr u64) [room (deref "v")]) (before 1 5)
#skip derived (on (.arr u64) [room (deref "v")]) (before 0 5) && !readsDefined (on (.arr u64) [room (deref "v")]) (before 0 5)
#skip derived (on (.arr u64) [room (deref "v")]) (before 1 6) && !readsDefined (on (.arr u64) [room (deref "v")]) (before 1 6)

/-- `forall k in 0..v^.len when k + 1 < v^.len: v^[k] <= v^[k + 1]`. -/
def adjacent (op : Cmp := .le) : Stated :=
  all "k" (len (deref "v")) (.cmp op (.index (deref "v") (n "k")) (.index (deref "v") (.add (n "k") (lit 1))))
    [lt (.add (n "k") (lit 1)) (len (deref "v"))]
#skip derived (on (.arr u64) [adjacent]) (adjacent)
#skip !derived (on (.arr u64) [adjacent]) (adjacent .lt)

/-- `forall k in 0..v^.len: v^[k].lo <= v^[k].hi`. -/
def ordered (op : Cmp := .le) : Stated :=
  all "k" (len (deref "v")) (.cmp op (lo (.index (deref "v") (n "k"))) (hi (.index (deref "v") (n "k"))))
#skip derived (on (.arr .pair) [ordered]) (ordered)
#skip !derived (on (.arr .pair) [ordered]) (ordered .lt)

/-- `forall x in 0..v^.len, y in 0..v^[x].len: v^[x][y] <= z`. -/
def cells (z : Int) : Stated :=
  let row := Term.index (deref "v") (n "x")
  .range { name := "cells", guards := [], concl := [le (.index row (n "y")) (lit z)],
           binders := [{ var := "x", lo := lit 0, hi := len (deref "v") }, { var := "y", lo := lit 0, hi := len row }] }
#skip derived (on (.arr (.arr u64)) [cells 5]) (cells 5)
#skip !derived (on (.arr (.arr u64)) [cells 5]) (cells 4)

/-- `forall x in 0..4, y in 0..4 when x != y: v[x] != v[y]`, or another
comparison of the two. -/
def pairs (v : Term) (op : Cmp := .ne) (guards : List Rel := [.cmp .ne (n "x") (n "y")]) : Stated :=
  .range { name := "pairs", guards, concl := [.cmp op (.index v (n "x")) (.index v (n "y"))],
           binders := [{ var := "x", lo := lit 0, hi := lit 4 }, { var := "y", lo := lit 0, hi := lit 4 }] }
#skip derived (owned [four (n "v"), pairs (n "v")]) (pairs (n "v"))
#skip derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v"))
#skip !derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v") .ne [])
#skip derived (on (.arr u64) [four (deref "v"), pairs (deref "v") .eq]) (pairs (deref "v") .eq)
#skip !derived (on (.arr u64) [four (deref "v"), pairs (deref "v")]) (pairs (deref "v") .eq)
#skip derived (on (.arr u64) [four (deref "v"), pairs (deref "v") .le]) (pairs (deref "v") .le)
#skip !derived (on (.arr u64) [four (deref "v"), pairs (deref "v") .le]) (pairs (deref "v") .lt)

/-- `forall k in 0..v^.len: v^[k] <= p^[k]`, with `v^.len <= p^.len`. -/
def under (op : Cmp := .le) : Stated := all "k" (len (deref "v")) (.cmp op (.index (deref "v") (n "k")) (.index (deref "p") (n "k")))
def shorter : Stated := .rel (le (len (deref "v")) (len (deref "p")))
#skip derived (on (.arr u64) [shorter, under]) (under)
#skip !derived (on (.arr u64) [shorter, under]) (under .lt)

/-- The definedness of a read under a binder, asked by itself. -/
def definedUnder (st : St) (top : Term) (t : Term) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := top }] t)
#skip definedUnder (on (.arr .pair) []) (len (deref "v")) (lo (.index (deref "v") (n "k")))
#skip !definedUnder (on (.arr .pair) []) (.add (len (deref "v")) (lit 1)) (lo (.index (deref "v") (n "k")))
#skip definedUnder (on (.arr u64) [four (deref "v")]) (lit 4) (.index (deref "v") back)

/-- `v^[i] <= z` from what a clause says of every element below a bound: the
clause reads each of them, `v^[i]` among them [STATE-6]. -/
def chosen (z : Int) : Stated := .rel (le (.index (deref "v") (n "i")) (lit z))
def first (z : Int) : Stated := all "k" (lit 4) (le (.index (deref "v") (n "k")) (lit z))
#skip derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (chosen 5)
#skip !derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (chosen 4)
#skip !derived (on (.arr u64) [four (deref "v"), first 5, .rel (le (n "i") (lit 4))]) (chosen 5)
-- A clause that reads one element says nothing of another.
#skip !derived (on (.arr u64) [four (deref "v"), .rel (le (.index (deref "v") (lit 0)) (lit 5)), .rel (lt (n "i") (lit 4))]) (chosen 5)

/-- `let r = if m < 10 { &xs } else { &ys };`, each element at most 5, and
`let t = if m < 10 { xs } else { ys };`. -/
def upto (x : Term) (z : Int) : Stated := all "k" (len x) (le (.index x (n "k")) (lit z))
def arrays : St := (ite ((stateAtEntry stSetting (sig [("xs", .arr u64, false), ("ys", .arr u64, false), ("m", u64, false)]
    [upto (n "xs") 5, upto (n "ys") 5, four (n "xs"), four (n "ys")])).applyAll (small ++ [.read "vx" "xs" [], .read "vy" "ys" []]))
  [.form "ra" "xs" [] (.ref (.arr u64)) none, .declare "r" "r" "ra" "r1", .declare "t" "t" "vx" "t1"]
  [.form "rb" "ys" [] (.ref (.arr u64)) none, .declare "r" "r" "rb" "r2", .declare "t" "t" "vy" "t2"])
#skip derived arrays (four (deref "r"))
#skip derived arrays (.rel (ge (.index (deref "r") (lit 3)) (lit 0)))
#skip derived arrays (upto (n "t") 5)
#skip derived arrays (upto (deref "r") 5)
#skip !derived arrays (upto (deref "r") 4)

end Clauses

/-! ## A call that passes on a reference parameter -/

namespace Forwarded

/-- `fn bump(p: &Pair) { bump(p: p); }`. -/
def pair : St := callContinuation stSetting ((stateAtEntry stSetting { sig [("p", .ref .pair, true)]
    [is (lo (deref "p")) 6, is (hi (deref "p")) 7] with fn := "bump" }).applyAll [.read "vp" "p" []]) (call "bump" "p" "vp" .pair)
#skip derived pair (is (hi (deref "p")) 7)
#skip !derived pair (is (lo (deref "p")) 6)

/-- `fn setSecond(q: &Array<Pair>, ..) { bump(p: &q^[i]); }`. -/
def item (x : String) : Term := .index (deref "q") (n x)
def every (f : Term → Term) (z : Int) (guards : List Rel := []) : Stated := all "a" (len (deref "q")) (le (f (item "a")) (lit z)) guards
def start (reqs : List Stated) : St := (stateAtEntry stSetting { sig [("q", .ref (.arr .pair), true), ("i", u64, false), ("j", u64, false)]
    ([.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j"))] ++ reqs)
    with fn := "setSecond" }).applyAll [.read "vi" "i" [], .lit "one" (u 1) u64]
def element (reqs : List Stated) : St :=
  callContinuation stSetting ((start reqs).applyAll [.form "re" "q^" [.index "vi"] (.ref .pair) none]) (call "bump" "p" "re" .pair)
def known : List Stated := [is (hi (item "i")) 7, is (lo (item "j")) 6, is (lo (item "i")) 6, is (len (deref "q")) 9]
#skip derived (element known) (is (hi (item "i")) 7)
#skip derived (element known) (is (lo (item "j")) 6)
#skip derived (element known) (is (len (deref "q")) 9)
#skip !derived (element known) (is (lo (item "i")) 6)
#skip derived (element [every hi 5, every lo 5]) (every hi 5)
#skip !derived (element [every hi 5, every lo 5]) (every hi 4)
#skip !derived (element [every hi 5, every lo 5]) (every lo 5)
#skip derived (element [every hi 5, every lo 5]) (every lo 5 [.cmp .ne (n "a") (n "i")])

/-- `loop invariant forall a in 0..q^.len: q^[a].lo <= 5 { set q^[i].lo = 1; }`: what
the next header input owes. -/
def loop : St := header stSetting ObligationProblem.derives (start [every lo 5])
  { name := "L", writes := [("q^", { path := [.index "*", .field "lo"] })],
    invariants := [match every lo 5 with | .range c => .range c | .rel r => .rel "r" r] }
#skip derived loop (every lo 5)
#skip !derived loop (every lo 4)
def body : St := loop.applyAll [.write "q^" [.index "vi", .field "lo"] (.value "one") "q1"]
#skip derived body (every lo 5)
#skip !derived body (every lo 4)

/-- `let r = if m < 10 { &q^[i] } else { &q^[j] };`, then the call. -/
def choice : St :=
  let st := (stateAtEntry stSetting { sig [("q", .ref (.arr .pair), true), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    ([.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j"))] ++ known)
    with fn := "setSecond" }).applyAll (small ++ [.read "vi" "i" [], .read "vj" "j" []])
  callContinuation stSetting ((ite st
    [.form "ra" "q^" [.index "vi"] (.ref .pair) none, .declare "r" "r" "ra" "r1"]
    [.form "rb" "q^" [.index "vj"] (.ref .pair) none, .declare "r" "r" "rb" "r2"]).applyAll [.read "vr" "r" []]) (call "bump" "p" "vr" .pair)
#skip derived choice (is (hi (item "i")) 7)
#skip derived choice (is (len (deref "q")) 9)
#skip !derived choice (is (lo (item "i")) 6)
#skip !derived choice (is (lo (item "j")) 6)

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

#skip derived st (is (at_ "xs" "j") 5)
#skip derived st (is (len (n "xs")) 9)
#skip !derived st (is (at_ "xs" "i") 5)
#skip derived (written []) (is (len (n "xs")) 9)
#skip !derived (written []) (is (at_ "xs" "j") 5)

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
#skip reads beside 6 8
#skip copies beside 6 8
#skip tight beside 6 8
/-- `if k < 10 { set w.hi = 1; }`. -/
def lowered : St := later "inner" (acts [set_ "w" "hi" "one" "w1"]) st
#skip reads lowered 6 8
#skip copies lowered 6 8
#skip tight lowered 6 8
/-- `if m < 10 { set w.hi = 1; }`, by the condition that chose the target. -/
def same : St := later "small" (acts [set_ "w" "hi" "one" "w1"]) st
#skip reads same 6 8
#skip copies same 6 8
#skip tight same 6 8
/-- `if k < 10 { set r^.secret = 1; }`. -/
def through : St := later "inner" (acts [.through "vr" [.field "secret"] (.value "one") "g1"]) st
#skip derived through (is (hi (n "w")) 7) && derived through (is (hi (n "z")) 8)
#skip reads through 6 8
#skip copies through 6 8
#skip tight through 6 8
/-- `if k < 10 { bump(p: r); }`. -/
def called : St := later "inner" bump st
#skip derived called (is (hi (n "w")) 7) && derived called (is (hi (n "z")) 8)
#skip derived called (atMost (hi (deref "r")) 8)
#skip derived (copy called "hi") (atMost (n "c") 8)
#skip !derived called (atMost (hi (deref "r")) 7)
#skip !derived called (is (lo (n "w")) 6) && !derived called (atMost (lo (deref "r")) 6)
/-- `bump(p: r);` after the branch. -/
def after : St := bump beside
#skip derived after (is (hi (n "w")) 7) && derived after (is (hi (n "z")) 8)
#skip derived after (atMost (hi (deref "r")) 8)
#skip !derived after (is (lo (n "w")) 6) && !derived after (is (lo (n "z")) 6)
def both : St := rebump called
#skip derived both (is (hi (n "w")) 7) && derived both (is (hi (n "z")) 8)
#skip !derived both (is (lo (n "w")) 6) && !derived both (is (lo (n "z")) 6)
/-- The header of a loop that writes `w.lo`. -/
def head : St := header stSetting (fun _ _ => false) st { name := "L", writes := [("w", { path := [.field "lo"] })] }
#skip derived head (atMost (hi (deref "r")) 8)
#skip derived (copy head "hi") (atMost (n "c") 8)
#skip !derived head (atMost (hi (deref "r")) 7) && !derived head (atMost (lo (deref "r")) 6)

/-- The same between a reference to one of two elements and a call. -/
def elements : St :=
  Elements.bump (later "inner" (acts [Elements.set_ "vd" "one" "ws1"])
    (Elements.st.applyAll [.row "inner" "<" ["vd", "ten"] T.bool]))
#skip Elements.kept.all (derived elements)
#skip Elements.lost.all (!derived elements ·)

/-! `q` is chosen by `k` as `r` is by `m`, of the same two roots. -/

/-- `let r = if m < 10 { &w } else { &z }; let q = if k < 10 { &w } else { &z };`. -/
def two : St :=
  (join stSetting "K" st
    [st.applyAll [.branch "inner" true "then2", .form "qw" "w" [] (.ref .pair) none, .declare "q" "q" "qw" "q1"],
     st.applyAll [.branch "inner" false "else2", .form "qz" "z" [] (.ref .pair) none, .declare "q" "q" "qz" "q2"]]).applyAll [.read "vq" "q" []]
/-- `set q^.secret = 1;`. -/
def viaOther : St := two.applyAll [.through "vq" [.field "secret"] (.value "one") "g1"]
#skip derived viaOther (is (hi (n "w")) 7) && derived viaOther (is (hi (n "z")) 8)
#skip reads viaOther 6 8
#skip copies viaOther 6 8
#skip tight viaOther 6 8
/-- `bump(p: q);`, and `bump(p: r);` after it. -/
def callOther : St := callContinuation stSetting two (call "bump" "p" "vq" .pair)
#skip derived callOther (is (hi (n "w")) 7) && derived callOther (is (hi (n "z")) 8)
#skip derived callOther (atMost (hi (deref "r")) 8)
#skip derived (copy callOther "hi") (atMost (n "c") 8)
#skip !derived callOther (atMost (hi (deref "r")) 7) && !derived callOther (atMost (lo (deref "r")) 6)
#skip derived (rebump callOther) (is (hi (n "w")) 7) && derived (rebump callOther) (is (hi (n "z")) 8)
#skip !derived (rebump callOther) (is (lo (n "w")) 6) && !derived (rebump callOther) (is (lo (n "z")) 6)
/-- `set r^.secret = 1;` twice. -/
def again2 : St := st.applyAll [.through "vr" [.field "secret"] (.value "one") "g1", .through "vr" [.field "secret"] (.value "one") "g2"]
#skip reads again2 6 8
#skip copies again2 6 8
#skip tight again2 6 8

/-- A call through `&w` itself after `if k < 10 { set w.secret = 1; }`. -/
def direct (s : St) : St := callContinuation stSetting (s.applyAll [.form "rd" "w" [] (.ref .pair) none]) (call "bump" "p" "rd" .pair)
#skip derived (direct beside) (is (hi (n "w")) 7) && derived (direct beside) (is (hi (n "z")) 8)
#skip !derived (direct beside) (is (lo (n "w")) 6)
#skip derived (direct through) (is (hi (n "w")) 7) && derived (direct through) (is (hi (n "z")) 8)
#skip !derived (direct through) (is (lo (n "w")) 6)
/-- The branch alone, read in the root. -/
def plainJoin : St := later "inner" (acts [set_ "w" "secret" "one" "w1"]) fork
#skip derived plainJoin (is (hi (n "w")) 7)
#skip !derived plainJoin (is (hi (n "w")) 6)
/-- And a second one, with no reference. -/
def joinTwice : St := join stSetting "K2" plainJoin
  [plainJoin.applyAll [.branch "small" true "t3", set_ "w" "secret" "one" "w2"], plainJoin.applyAll [.branch "small" false "e3"]]
#skip derived joinTwice (is (hi (n "w")) 7) && derived joinTwice (is (lo (n "w")) 6)
#skip !derived joinTwice (is (hi (n "w")) 6)
/-- The second branch changes `w.hi`: only what both of its paths hold is known. -/
def joinLowered : St := join stSetting "K2" plainJoin
  [plainJoin.applyAll [.branch "small" true "t3", set_ "w" "hi" "one" "w2"], plainJoin.applyAll [.branch "small" false "e3"]]
#skip derived joinLowered (atMost (hi (n "w")) 7) && derived joinLowered (is (lo (n "w")) 6)
#skip !derived joinLowered (is (hi (n "w")) 7) && !derived joinLowered (atMost (hi (n "w")) 6)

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
#skip derived (over false [four (vs false), mirrored false]) (mirrored false)
#skip derived (over true [four (vs true), mirrored true]) (mirrored true)
#skip !derived (over true [four (vs true), mirrored true]) (mirrored true .lt)
/-- `forall k in 0..4: v[3 - k] <= z` from `forall k in 0..4: v[k] <= 5`. -/
def reversed (r : Bool) (z : Int) : Stated := all "k" (lit 4) (le (at' r (.sub (lit 3) (n "k"))) (lit z))
def firstOf (r : Bool) : Stated := all "k" (lit 4) (le (at' r (n "k")) (lit 5))
#skip derived (over false [four (vs false), firstOf false]) (reversed false 5)
#skip derived (over true [four (vs true), firstOf true]) (reversed true 5)
#skip !derived (over true [four (vs true), firstOf true]) (reversed true 4)
/-- `forall k in 0..4: v[i + k] >= 0, v[3 - k] >= 0`. -/
def twoForms (r : Bool) : Stated :=
  .range { name := "forms", guards := [], binders := [{ var := "k", lo := lit 0, hi := lit 4 }],
           concl := [pos (at' r (.add (n "i") (n "k"))), pos (at' r (.sub (lit 3) (n "k")))] }
#skip derived (over false [four (vs false), room (vs false)]) (twoForms false)
#skip derived (over true [four (vs true), room (vs true)]) (twoForms true)
#skip derived (over true [four (vs true)]) (twoForms true) && !readsDefined (over true [four (vs true)]) (twoForms true)
/-- `forall k in 0..4: v[i - k] >= 0`, `3 <= i < v.len`. -/
def down (r : Bool) (top : Int := 4) : Stated := all "k" (lit top) (pos (at' r (.sub (n "i") (n "k"))))
def high (r : Bool) : List Stated := [.rel (lt (n "i") (len (vs r))), .rel (ge (n "i") (lit 3))]
#skip derived (over false (high false)) (down false)
#skip derived (over true (high true)) (down true)
#skip derived (over true (high true)) (down true 5) && !readsDefined (over true (high true)) (down true 5)
/-- `forall k in 0..9 when i + k < v.len: v[i + k] >= 0`. -/
def guarded (r : Bool) (op : Cmp := .lt) : Stated :=
  all "k" (lit 9) (pos (at' r (.add (n "i") (n "k")))) [.cmp op (.add (n "i") (n "k")) (len (vs r))]
#skip derived (over false []) (guarded false)
#skip derived (over true []) (guarded true)
#skip derived (over true []) (guarded true .le)
/-- `forall x in 0..2, y in 0..2: v[x + y] >= 0`, `v.len >= 4`. -/
def summed (r : Bool) : Stated := clause2 2 2 [pos (at' r (.add (n "x") (n "y")))]
#skip derived (over false [four (vs false)]) (summed false)
#skip derived (over true [four (vs true)]) (summed true) && readsDefined (over true [four (vs true)]) (summed true)
#skip derived (over true []) (summed true) && !readsDefined (over true []) (summed true)
#skip !derived (over true [four (vs true)]) (clause2 2 2 [ge (at' true (.add (n "x") (n "y"))) (lit 1)])
/-- Each conclusion of a clause holds where its own reads are defined, whatever the
others' are, and one that fails there is one the clause fails by. -/
def apart (z : Int) : Stated := clause2 9 2 [pos (at' true (.add (n "x") (n "y"))), le (at' true (n "x")) (lit z)]
#skip derived (over true [four (vs true), all "k" (len (vs true)) (le (at' true (n "k")) (lit 5))]) (apart 5)
#skip !derived (over true [four (vs true), all "k" (len (vs true)) (le (at' true (n "k")) (lit 5))]) (apart 4)

/-- `forall k in 0..4: v^[i + k] <= p^[k]`, a run of one parameter and another. -/
def copied (op : Cmp := .le) : Stated := all "k" (lit 4) (.cmp op (.index (deref "v") (.add (n "i") (n "k"))) (.index (deref "p") (n "k")))
def rooms : List Stated := [room (deref "v"), four (deref "p")]
#skip derived (on (.arr u64) (rooms ++ [copied])) (copied)
#skip !derived (on (.arr u64) (rooms ++ [copied])) (copied .lt)
#skip derived (on (.arr u64) (rooms ++ [copied .eq])) (copied .eq)
#skip derived (on (.arr u64) (rooms ++ [copied .eq])) (copied .le)

/-- `forall k in 0..9 when k < v.len: v[k] <= z`. -/
def short (r : Bool) (c : Rel) (op : Cmp := .lt) : Stated := all "k" (lit 9) c [.cmp op (n "k") (len (vs r))]
def cap (r : Bool) (z : Int) : Rel := le (at' r (n "k")) (lit z)
#skip derived (over false []) (short false (pos (at' false (n "k"))))
#skip derived (over true []) (short true (pos (at' true (n "k"))))
#skip derived (over true []) (short true (pos (at' true (n "k"))) .le)
#skip !derived (over true []) (short true (ge (at' true (n "k")) (lit 1)) .le)
#skip derived (over false [short false (cap false 5)]) (short false (cap false 5))
#skip derived (over true [short true (cap true 5)]) (short true (cap true 5))
#skip !derived (over true [short true (cap true 5)]) (short true (cap true 4))
#skip derived (over true [short true (cap true 5), .rel (ge (len (vs true)) (lit 0))]) (short true (cap true 5))
#skip derived (over true [short true (cap true 5), .rel (lt (n "i") (len (vs true))), .rel (lt (n "i") (lit 9))]) (.rel (le (at' true (n "i")) (lit 5)))
#skip derived (over true [.rel (ge (len (vs true)) (lit 0))]) (guarded true)

/-! ### An element a clause reads under its binder -/

def inLen : Stated := .rel (lt (n "i") (len (deref "v")))
def los : Stated := all "k" (len (deref "v")) (le (lo (.index (deref "v") (n "k"))) (lit 5))
def one (f : Term → Term) (z : Int) : Stated := .rel (le (f (.index (deref "v") (n "i"))) (lit z))
#skip derived (on (.arr .pair) [inLen, los]) (one lo 5)
#skip !derived (on (.arr .pair) [inLen, los]) (one lo 4)
#skip !derived (on (.arr .pair) [inLen, los]) (one hi 5)
#skip !derived (on (.arr .pair) [los]) (one lo 5)
/-- `v^[i][i]` from the clause over each `v^[x][y]`. -/
def cell (z : Int) : Stated := .rel (le (.index (.index (deref "v") (n "i")) (n "i")) (lit z))
def cellIn : List Stated := [inLen, .rel (lt (n "i") (len (.index (deref "v") (n "i")))), Clauses.cells 5]
#skip derived (on (.arr (.arr u64)) cellIn) (cell 5)
#skip !derived (on (.arr (.arr u64)) cellIn) (cell 4)
/-- `v^[p^[i]] <= 5`, `p^[i] < 4`. -/
def via (z : Int) : Stated := .rel (le (.index (deref "v") (.index (deref "p") (n "i"))) (lit z))
def viaIn : List Stated := [four (deref "v"), .rel (lt (n "i") (len (deref "p"))), .rel (lt (.index (deref "p") (n "i")) (lit 4)), first 5]
#skip derived (on (.arr u64) viaIn) (via 5)
#skip !derived (on (.arr u64) viaIn) (via 4)
-- `entry(v^[i]) <= 5`.
#skip derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (.rel (le (.entry (.index (deref "v") (n "i"))) (lit 5)))
#skip !derived (on (.arr u64) [four (deref "v"), first 5, .rel (lt (n "i") (lit 4))]) (.rel (le (.entry (.index (deref "v") (n "i"))) (lit 4)))

/-! ### Variants -/

def ops (r : Bool) (reqs : List Stated) : St := Payloads.array r reqs
def isNot (r : Bool) (x v : String) : Rel := .isV (Payloads.el r x) true v
/-- `forall k in 0..ops.len: ops[k] is not Halt`. -/
def noHalt (r : Bool) : Stated := all "k" (Payloads.top r) (isNot r "k" "Halt")
#skip derived (ops false [Payloads.under false, noHalt false, .rel (isNot false "i" "Jump")]) (branch (Payloads.el false "i"))
#skip derived (ops true [Payloads.under true, noHalt true, .rel (isNot true "i" "Jump")]) (branch (Payloads.el true "i"))
#skip !derived (ops true [Payloads.under true, noHalt true]) (branch (Payloads.el true "i"))
/-- `forall k in 0..ops.len when ops[k] is not Halt, ops[k] is not Jump: ops[k].Branch.c >= 0`. -/
def excluded (r : Bool) (gs : List String) : Stated := all "k" (Payloads.top r) (pos (bc (Payloads.el r "k"))) (gs.map (isNot r "k"))
#skip derived (ops false []) (excluded false ["Halt", "Jump"])
#skip derived (ops true []) (excluded true ["Halt", "Jump"])
#skip !derived (ops true []) (excluded true ["Halt"])

/-- `setSecond(q: &q^[i].Branch.t);`, a variant's field of an element of a parameter's referent. -/
def item (x : String) : Term := .index (deref "q") (n x)
def through : St := callContinuation stSetting ((stateAtEntry stSetting { sig [("q", .ref (.arr .insn), true), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (deref "q"))), .rel (lt (n "j") (len (deref "q"))), .rel (.cmp .ne (n "i") (n "j")),
     branch (item "i"), branch (item "j"), is (bc (item "i")) 4, is (bt (item "i")) 3, is (bt (item "j")) 5]
    with fn := "setSecond" }).applyAll [.read "vi" "i" [], .form "re" "q^" [.index "vi", .payload "Branch" "t"] (.ref u64) none])
  (call "setSecond" "q" "re" u64)
#skip derived through (branch (item "i")) && derived through (branch (item "j"))
#skip derived through (is (bc (item "i")) 4)
#skip derived through (is (bt (item "j")) 5)
#skip !derived through (is (bt (item "i")) 3)

/-- `let r = if m < 10 { &ops[i] } else { &ops[j] };`, both holding `Branch`. -/
def chosen (g : String) : St := (ite ((stateAtEntry stSetting (sig [("ops", .arr .insn, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)]
    [.rel (lt (n "i") (len (n "ops"))), .rel (lt (n "j") (len (n "ops"))), branch (at_ "ops" "i"), .rel (.isV (at_ "ops" "j") false g),
     .rel (le (bc (at_ "ops" "i")) (lit 3)), .rel (le (bc (at_ "ops" "j")) (lit 4))])).applyAll (small ++ [.read "vi" "i" [], .read "vj" "j" []]))
  [.form "ra" "ops" [.index "vi"] (.ref .insn) none, .declare "r" "r" "ra" "r1"]
  [.form "rb" "ops" [.index "vj"] (.ref .insn) none, .declare "r" "r" "rb" "r2"])
#skip derived (chosen "Branch") (branch (deref "r"))
#skip derived (chosen "Branch") (.rel (le (bc (deref "r")) (lit 4)))
#skip !derived (chosen "Branch") (.rel (le (bc (deref "r")) (lit 3)))
#skip !derived (chosen "Jump") (branch (deref "r"))

end Forms

/-! ## Reads in a clause that name no binder, or not every one -/

namespace Closed

open Clauses (on four)
open Forms (vs at' over cap)

/-- `forall k in 0..v.len: v[0] <= v[k]`: the first is the least. -/
def least (r : Bool) (op : Cmp := .le) : Stated := all "k" (len (vs r)) (.cmp op (at' r (lit 0)) (at' r (n "k")))
#skip derived (over false [least false]) (least false)
#skip derived (over true [least true]) (least true)
#skip !derived (over true [least true]) (least true .lt)
/-- `forall k in 0..v.len: v[k] <= v[v.len - 1]`: the last is the greatest. -/
def greatest (r : Bool) (op : Cmp := .le) : Stated := all "k" (len (vs r)) (.cmp op (at' r (n "k")) (at' r (.sub (len (vs r)) (lit 1))))
#skip derived (over false [greatest false]) (greatest false)
#skip derived (over true [greatest true]) (greatest true)
#skip !derived (over true [greatest true]) (greatest true .lt)
/-- `forall k in 0..9 when k < v.len, v[0] <= 3: v[k] <= z`. -/
def ifFirst (r : Bool) (z : Int) (gs : List Rel := [lt (n "k") (len (vs r)), le (at' r (lit 0)) (lit 3)]) : Stated := all "k" (lit 9) (cap r z) gs
#skip derived (over false [four (vs false), ifFirst false 5]) (ifFirst false 5)
#skip derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 5)
#skip !derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 4)
#skip !derived (over true [four (vs true), ifFirst true 5]) (ifFirst true 5 [lt (n "k") (len (vs true))])
/-- `forall x in 0..9, y in 0..9 when x < y, y < v.len: v[x] <= v[y]`. -/
def sorted (r : Bool) (op : Cmp := .le) : Stated :=
  .range { name := "sorted", guards := [lt (n "x") (n "y"), lt (n "y") (len (vs r))], concl := [.cmp op (at' r (n "x")) (at' r (n "y"))],
           binders := [{ var := "x", lo := lit 0, hi := lit 9 }, { var := "y", lo := lit 0, hi := lit 9 }] }
#skip derived (over false [sorted false]) (sorted false)
#skip derived (over true [sorted true]) (sorted true)
#skip !derived (over true [sorted true]) (sorted true .lt)
/-- `forall k in 0..9 when k < v^.len, k < p^.len: v^[k] <= p^[k]`. -/
def pointwise (op : Cmp := .le) (gs : List Rel := [lt (n "k") (len (deref "v")), lt (n "k") (len (deref "p"))]) : Stated :=
  all "k" (lit 9) (.cmp op (.index (deref "v") (n "k")) (.index (deref "p") (n "k"))) gs
#skip derived (on (.arr u64) [pointwise]) (pointwise)
#skip !derived (on (.arr u64) [pointwise]) (pointwise .lt)
#skip !derived (on (.arr u64) [pointwise]) (pointwise .le [lt (n "k") (len (deref "v"))])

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
#skip w7z8 (chain 3 start) && w6z7 (chain 3 start)
#skip reads (chain 3 start) 6 8
#skip copies (chain 1 start) 6 8
#skip copies (chain 2 start) 6 8
#skip derived (copy (chain 2 start) "hi") (atMost (n "c") 8)
#skip derived (copy (chain 2 start) "lo") (atMost (n "c") 6)
#skip derived (copy (chain 3 start) "hi") (atMost (n "c") 8)
#skip tight (chain 3 start) 6 8
#skip w7z8 (chain 7 start)
#skip derived (chain 7 start) (atMost (hi (deref "r")) 8)
#skip !derived (chain 7 start) (atMost (hi (deref "r")) 7)
/-- `m` times `if .. { set r^.secret = 1; }`, and `m` times `if .. { bump(p: r); }`. -/
def chainR (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [through "secret" "one" s!"g{i}"]) id st) start
def chainB (m : Nat) : St := (List.range m).foldl (fun st i => iff i (bump i) id st) start
#skip w7z8 (chainR 3) && reads (chainR 3) 6 8
#skip copies (chainR 1) 6 8
#skip copies (chainR 2) 6 8
#skip tight (chainR 3) 6 8
#skip w7z8 (chainB 3) && derived (chainB 3) (atMost (hi (deref "r")) 8)
#skip !derived (chainB 3) (atMost (hi (deref "r")) 7) && !derived (chainB 3) (is (lo (n "w")) 6)
#skip derived (chainR 6) (atMost (hi (deref "r")) 8)
#skip derived (chainB 6) (atMost (hi (deref "r")) 8)

/-- An `if` inside each arm of an `if`, each writing through `r` or calling. -/
def inside : St := iff 0 (fun st => iff 1 (acts [through "secret" "one" "g1"]) (bump 1) st)
  (fun st => iff 2 (acts [set_ "w" "secret" "one" "w2"]) (acts [set_ "z" "lo" "one" "z2"]) st) start
#skip w7z8 inside
#skip derived inside (atMost (hi (deref "r")) 8)
#skip derived (copy inside "hi") (atMost (n "c") 8)
#skip w6z7 inside && !derived inside (atMost (hi (deref "r")) 7) && !derived inside (is (lo (n "w")) 6) && !derived inside (is (lo (n "z")) 6)
/-- The same where one of the four paths changes `w.hi`. -/
def insideHi : St := iff 0 (fun st => iff 1 (acts [set_ "w" "hi" "one" "w1"]) (bump 1) st)
  (fun st => iff 2 (acts [set_ "w" "secret" "one" "w2"]) id st) start
#skip derived insideHi (atMost (hi (n "w")) 7) && derived insideHi (is (hi (n "z")) 8)
#skip !derived insideHi (is (hi (n "w")) 7) && !derived insideHi (atMost (hi (n "w")) 6)

/-! Loops between branches, and branches in a loop's body. -/
def loop (l : String) (ws : List (String × ChangedPlace)) (st : St) : St := header stSetting (fun _ _ => false) st { name := l, writes := ws }
def secrets : List (String × ChangedPlace) := [("w", { path := [.field "secret"] }), ("z", { path := [.field "secret"] })]
def los : List (String × ChangedPlace) := [("w", { path := [.field "lo"] }), ("z", { path := [.field "lo"] })]
def between : St := loop "L2" los (iff 1 (acts [through "secret" "one" "g1"]) id (loop "L1" secrets (chain 1 start)))
#skip w7z8 between && derived between (atMost (hi (deref "r")) 8)
#skip derived (copy between "hi") (atMost (n "c") 8)
#skip w6z7 between && !derived between (atMost (hi (deref "r")) 7) && !derived between (is (lo (n "w")) 6)
/-- `loop { if .. { bump(p: r); } if .. { set r^.secret = 1; } }`, after its body. -/
def body : St := iff 1 (acts [through "secret" "one" "g1"]) id (iff 0 (bump 0) id (loop "L" (secrets ++ los) start))
#skip w7z8 body && derived body (atMost (hi (deref "r")) 8)
#skip w6z7 body && !derived body (atMost (hi (deref "r")) 7) && !derived body (is (lo (n "z")) 6)
/-- A loop that changes `w.hi` between two branches that do not. -/
def loopHi : St := iff 1 (acts [set_ "w" "secret" "one" "w9"]) id (loop "L" [("w", { path := [.field "hi"] })] (chain 1 start))
#skip derived loopHi (is (lo (n "w")) 6) && derived loopHi (is (hi (n "z")) 8)
#skip !derived loopHi (is (hi (n "w")) 7)

/-! A change of the field itself, before or after steps beside it: what both ways of
a join give of it is kept at the next join [DER-1]. -/
def early : St := chain 3 (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id start)
#skip derived early (atMost (hi (n "w")) 7) && derived early (atMost (hi (deref "r")) 8)
#skip !derived early (is (hi (n "w")) 7) && !derived early (is (hi (n "w")) 1)
def late : St := iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start)
#skip derived late (atMost (hi (n "w")) 7)
#skip derived late (atMost (hi (deref "r")) 8)
#skip derived (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 1 start)) (atMost (hi (deref "r")) 8)
#skip derived (iff 6 (acts [set_ "w" "secret" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start))) (atMost (hi (n "w")) 7)
#skip derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id start)) (atMost (hi (n "w")) 7)
#skip derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start))) (atMost (hi (n "w")) 7)
#skip !derived (iff 6 (acts [set_ "w" "hi" "one" "v6"]) id (iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (chain 2 start))) (atMost (hi (n "w")) 6)
#skip !derived late (is (hi (n "w")) 7) && !derived late (atMost (hi (deref "r")) 7)
/-- Each arm of one `if` writes `w.hi`, both the same number. -/
def equal : St := chain 2 (iff 5 (acts [set_ "w" "hi" "one" "v5"]) (acts [set_ "w" "hi" "one" "v6"]) start)
#skip derived equal (is (hi (n "w")) 1)
#skip !derived equal (is (hi (n "w")) 7)

/-! Copies: `let t = w;`, `set w = t;` and `let t = r^;` among the branches. A write to
one field of the last loses the others (`limit`, #2093). -/
def snapshot (x : String) (v ver : String) : List (Act stSetting) := [.read v x [], .declare "t" "t" v ver]
def copied : St := iff 5 (acts [.write "t" [.field "secret"] (.value "one") "t5"]) id ((chain 2 start).applyAll (snapshot "w" "vt" "t0"))
#skip derived copied (is (hi (n "t")) 7) && derived copied (is (lo (n "t")) 6)
#skip !derived copied (is (hi (n "t")) 8)
def back : St := chain 2 ((iff 5 (acts [set_ "w" "hi" "one" "v5"]) id (start.applyAll (snapshot "w" "vt" "t0"))).applyAll [.read "vb" "t" [], .write "w" [] (.value "vb") "w9"])
#skip derived back (is (hi (n "w")) 7) && derived back (atMost (hi (deref "r")) 8)
#skip !derived back (is (hi (n "w")) 1)
def whole (m : Nat) : St := iff 5 (acts [.write "t" [.field "secret"] (.value "one") "t5"]) id
  ((chainR m).applyAll [.readThrough "vt" "vr" [], .declare "t" "t" "vt" "t0"])
#skip (whole 0).WellFormed && (copy (chain 3 start) "hi").WellFormed && late.WellFormed
def wholeOnly : St := start.applyAll [.readThrough "vt" "vr" [], .declare "t" "t" "vt" "t0"]
#skip derived wholeOnly (atMost (hi (n "t")) 8)
#skip limit (wholeOnly.applyAll [.write "t" [.field "secret"] (.value "one") "t5"]) (atMost (hi (n "t")) 8)
#skip limit (whole 0) (atMost (hi (n "t")) 8)
#skip limit (whole 1) (atMost (hi (n "t")) 8)
#skip limit (whole 2) (atMost (hi (n "t")) 8)
#skip !derived (whole 2) (atMost (hi (n "t")) 7)

/-! Elements: the same behind a subscript, with the length and a range fact. -/
def among : St := (ite ((stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++ (Elements.names ++ flags).map (fun x => (x, u64, false))) Elements.known)).applyAll
    (small ++ Elements.names.map (fun x => (.read s!"v{x}" x [] : Act stSetting)) ++ [.lit "one" (u 1) u64]))
  (Elements.to "i") (Elements.to "j")).applyAll [.read "vr" "r" []]
def elem (i : Nat) (x f : String) : Act stSetting := .write "ws" [.index x, .field f] (.value "one") s!"ws{i}"
def elements : St := iff 3 (bump 3) id (iff 2 (acts [elem 2 "vd" "secret"]) id (iff 1 (acts [elem 1 "vi" "secret"]) id among))
#skip derived elements Elements.hiI && derived elements Elements.hiJ
#skip derived elements Elements.length
#skip derived elements (.rel (le (hi (deref "r")) (lit 8)))
#skip Elements.lost.all (!derived elements ·)
#skip !derived elements (.rel (le (hi (deref "r")) (lit 7)))
def rangeEntry (bounds : List Stated) : St :=
  (stateAtEntry stSetting (sig ([("ws", .arr .pair, false), ("m", u64, false)] ++
    ("i" :: flags).map (fun x => (x, u64, false)))
    (.rel (lt (n "i") (len (n "ws"))) :: bounds))).applyAll
      (small ++ [.read "vi" "i" [], .lit "one" (u 9) u64])

def ranged (m : Nat) : St :=
  (List.range m).foldl (fun st i => iff i (acts [elem i "vi" "lo"]) id st)
    (rangeEntry [Elements.every lo 5, Elements.every hi 5])
#skip derived (ranged 1) (Elements.every hi 5)
#skip !derived (ranged 1) (Elements.every hi 4)
#skip !derived (ranged 1) (Elements.every lo 5)
#skip (ranged 2).WellFormed && derived (ranged 2) (.rel (le (hi (at_ "ws" "i")) (lit 5)))
/-- The same two conditional calls, with or without their carried
postconditions. Stopping at the read map retains the writes, result and
observations of the call. `bump` has no explicit postcondition. -/
def conditionalCalls (entry : St) (ordered : Bool) : St :=
  (List.range 2).foldl (fun st i =>
    let info := { call "bump" "p" "ri" .pair with result := s!"b{i}", site := s!"call{i}" }
    iff i (fun arm => if ordered then callContinuation stSetting arm info
      else (callReadMap stSetting arm info).1) id st)
    (entry.applyAll [.form "ri" "ws" [.index "vi"] (.ref .pair) none])

/-- With neither an entry bound on `lo` nor the postcondition `lo <= hi`,
the preserved high field cannot supply a bound on the low field. -/
def unorderedCalls : St := conditionalCalls (rangeEntry [Elements.every hi 5]) false

#skip derived unorderedCalls (.rel (le (hi (at_ "ws" "i")) (lit 5)))
#skip derived unorderedCalls (Elements.every hi 5)
#skip limit unorderedCalls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#skip limit unorderedCalls (Elements.every lo 5)

/-- Even with the entry bound, a call can replace `lo`. The postcondition
must participate on the paths that took either call. -/
def unboundedWrites : St := conditionalCalls (ranged 0) false

#skip limit unboundedWrites (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#skip limit unboundedWrites (Elements.every lo 5)

def calls : St := conditionalCalls (ranged 0) true
#skip derived calls (.rel (le (hi (at_ "ws" "i")) (lit 5)))
#skip derived calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))
#skip !derived calls (.rel (le (lo (at_ "ws" "i")) (lit 4)))
#skip derived calls (Elements.every hi 5)
#skip !derived calls (Elements.every hi 4)
#skip !derived calls (Elements.every lo 4)
#skip derived calls (Elements.every lo 5)
#skip derived (ranged 2) (Elements.every hi 5)
#skip !derived (ranged 2) (Elements.every hi 4)
#skip derived (ranged 2) (.rel (le (hi (at_ "ws" "i")) (lit 5)))

/-- `if .. { set xs[0] = 1; }` `m` times: `xs[1]` is one value, the subscripts being literals
[STATE-3], and keeps what is known of it. -/
def literals (m : Nat) : St := (List.range m).foldl (fun st i => iff i (acts [.write "xs" [.index "zero"] (.value "one") s!"xs{i}"]) id st)
  ((stateAtEntry stSetting (sig ([("xs", .arr u64, false), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (len (n "xs")) 4, is (.index (n "xs") (lit 1)) 5, is (.index (n "xs") (lit 0)) 5])).applyAll (small ++ [.lit "zero" (u 0) u64, .lit "one" (u 1) u64]))
#skip derived (literals 1) (is (.index (n "xs") (lit 1)) 5)
#skip derived (literals 2) (is (len (n "xs")) 4)
#skip derived (literals 2) (is (.index (n "xs") (lit 1)) 5)
#skip !derived (literals 2) (is (.index (n "xs") (lit 0)) 5)

/-! A variant's field, and a parameter's referent. -/
def variants : St := (List.range 3).foldl (fun st i => iff i (acts [.write "e" [.payload "Branch" "t"] (.value "one") s!"e{i}"]) id st)
  ((stateAtEntry stSetting (sig ([("e", .insn, false), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [Payloads.branch (n "e"), is (Payloads.bt (n "e")) 3, is (Payloads.bc (n "e")) 4])).applyAll (small ++ [.lit "one" (u 1) u64]))
#skip derived variants (Payloads.branch (n "e"))
#skip derived variants (is (Payloads.bc (n "e")) 4)
#skip !derived variants (is (Payloads.bt (n "e")) 3)
def referent : St := (List.range 3).foldl (fun st i => iff i (fun st => callContinuation stSetting st
    { call "bump" "p" "vp" .pair with result := s!"b{i}", site := s!"call{i}" }) id st)
  ((stateAtEntry stSetting { sig ([("p", .ref .pair, true), ("m", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [is (lo (deref "p")) 6, is (hi (deref "p")) 7] with fn := "bump" }).applyAll (small ++ [.read "vp" "p" []]))
#skip derived referent (is (hi (deref "p")) 7)
#skip !derived referent (is (lo (deref "p")) 6)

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
#skip derived (beside 1 (base [sorted h])) (sorted h)
#skip derived (beside 2 (base [sorted h])) (sorted h)
#skip derived (beside 4 (base [sorted h])) (sorted h)
#skip !derived (beside 2 (base [sorted h])) (sorted h .lt)
#skip !derived (beside 2 (base [sorted l])) (sorted l)
#skip derived (beside 2 (base [sorted h .ne])) (sorted h .ne)
#skip derived (beside 2 (base [sorted h, .rel (lt (n "j") (n "i"))])) (.rel (le (h (n "j")) (h (n "i"))))

/-! A read whose subscript is a read: `hi` is its own inverse. -/
def inside : Stated := eachW (lt (h (n "k")) (len (n "ws")))
def inverse : Stated := eachW (eq (h (h (n "k"))) (n "k"))
def back (op : Cmp := .eq) : Stated := .rel (.cmp op (h (h (n "i"))) (n "i"))
#skip !derived (beside 2 (base [inside])) inverse
/-- Two elements with one `hi` are one element. -/
def distinct : Stated := two [.cmp .ne (h (n "x")) (h (n "y"))] [.cmp .ne (n "x") (n "y")] (len (n "ws")) (len (n "ws"))
-- `hi` is one to one where it is its own inverse, as before the branches (#2093).
#skip limit (beside 2 (base [inside, inverse])) distinct
def owed (t : Term) : Obligation := .scopedDefined .localInvariant 0 [{ var := "k", lo := lit 0, hi := len (n "ws") }] t
-- Each `hi` is a subscript, so its read under a binder is defined (#2093).
#skip !ObligationProblem.derives (beside 2 (base [inside])) (owed (h (h (n "k"))))
#skip !ObligationProblem.derives (beside 2 (base [])) (owed (h (h (n "k"))))

/-! Reads in guards. -/
def ifLo (z : Int) : Stated := eachW (le (h (n "k")) (lit 5)) [le (l (n "k")) (lit z)]
def secret (m : Nat) (st : St) : St := times m "ws" [.index "vi", .field "secret"] st
-- A guard that reads a field, once a branch wrote beside it, or wrote it a value that only narrows the guard (#2093).
#skip limit (secret 1 (base [ifLo 3])) (ifLo 3)
#skip !derived (secret 3 (base [ifLo 3])) (ifLo 4)
-- A changed guard: `lo` is 9 at `i`, so the clause still holds there.
#skip limit (beside 1 (base [ifLo 3])) (ifLo 3)
#skip limit ((base [ifLo 3]).applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "wsx"]) (ifLo 3)
def ifHigh : Stated := eachW (le (h (n "k")) (lit 5)) [ge (l (n "k")) (lit 4)]
#skip !derived (beside 2 (base [ifHigh])) ifHigh
def except (f : Term → Term) (z : Int) : Stated := eachW (le (f (n "k")) (lit z)) [.cmp .ne (n "k") (n "i")]
#skip derived (beside 1 (base [eachW (le (l (n "k")) (lit 5))])) (except l 5)
#skip !derived (beside 2 (base [eachW (le (l (n "k")) (lit 5))])) (except l 4)
#skip !derived (beside 2 (base [eachW (le (l (n "k")) (lit 5))])) (eachW (le (l (n "k")) (lit 5)))

/-! The field changed once, and steps beside it. -/
def hiOnce (st : St) : St := iff 6 (acts [.write "ws" [.index "vi", .field "hi"] (.value "one") "h6"]) id st
def bound : Stated := Elements.every hi 5
#skip derived (beside 2 (hiOnce (base [bound]))) (except h 5)
#skip derived (beside 2 (hiOnce (base [bound]))) (Elements.every hi 9)
#skip !derived (beside 2 (hiOnce (base [bound]))) bound
#skip !derived (hiOnce (beside 2 (base [bound]))) bound
#skip !derived ((beside 2 (base [bound])).applyAll [.read "vj0" "us" [.index "vi"], .write "ws" [.index "vi"] (.value "vj0") "e6"]) bound

/-! Loops. -/
def loop' (name : String) (f : String) (invs : List Stated) (st : St) : St := header stSetting (fun _ _ => true) st
  { name, writes := [("ws", { path := [.index "*", .field f] })],
    invariants := invs.map fun s => match s with | .range c => .range c | .rel r => .rel "r" r }
#skip derived (loop' "L" "lo" [] (beside 2 (base [bound]))) bound
#skip derived (beside 2 (loop' "L" "lo" [] (beside 1 (base [bound]))) 3) bound
#skip !derived (beside 2 (loop' "L" "hi" [] (beside 1 (base [bound]))) 3) bound
#skip derived (beside 2 (loop' "L" "hi" [Elements.every hi 7] (beside 1 (base [bound]))) 3) (Elements.every hi 7)
#skip !derived (beside 2 (loop' "L" "hi" [Elements.every hi 7] (beside 1 (base [bound]))) 3) bound
#skip derived (loop' "L" "lo" [] (beside 2 (base [sorted h]))) (sorted h)

/-! Copies. -/
def hU (x : String) (z : Int) : Stated := all "k" (len (n x)) (le (hi (at_ x "k")) (lit z))
def copyOf (x y : String) (st : St) : St := st.applyAll [.read s!"v{x}'" x [], .declare y y s!"v{x}'" s!"{y}0"]
#skip derived (copyOf "ws" "t" (beside 2 (base [bound]))) (hU "t" 5)
#skip derived (times 2 "t" [.index "vi", .field "lo"] (copyOf "ws" "t" (beside 1 (base [bound]))) 3) (hU "t" 5)
#skip !derived (times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (beside 1 (base [bound]))) 3) (hU "t" 5)
#skip derived (times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (beside 1 (base [bound]))) 3) bound
/-- `t` is a copy of `ws`, and either subscript or read may be of the other. -/
def mixed (a b : String) : Stated := all "k" (len (n "ws")) (eq (hi (.index (n a) (hi (at_ b "k")))) (n "k"))
#skip derived (copyOf "ws" "t" (base [inside, inverse])) (mixed "t" "ws")
#skip derived (copyOf "ws" "t" (base [inside, inverse])) (mixed "ws" "t")
#skip derived (copyOf "ws" "t" (base [inside, inverse])) (.rel (eq (hi (.index (n "t") (hi (at_ "t" "i")))) (n "i")))
#skip !derived (copyOf "ws" "t" (beside 2 (base [inside]))) (mixed "t" "t")
/-- `t` is `ws` with one `hi` changed: a clause with reads of both. -/
def pair_ (op : Cmp) : Stated := all "k" (len (n "ws")) (.cmp op (hi (at_ "ws" "k")) (hi (at_ "t" "k")))
def lowerCopy : St := times 2 "t" [.index "vi", .field "hi"] (copyOf "ws" "t" (base [bound]))
#skip derived lowerCopy (pair_ .le)
#skip !derived lowerCopy (pair_ .eq)
#skip derived (times 2 "t" [.index "vi", .field "lo"] (copyOf "ws" "t" (beside 2 (base []))) 3) (pair_ .eq)

/-! An element below a row, and a copied row. -/
def cellHi (z : Int) : Stated :=
  .range { name := "cells", guards := [], concl := [le (hi (.index (at_ "g" "x") (n "y"))) (lit z)], binders := [{ var := "x", lo := lit 0, hi := len (n "g") }, { var := "y", lo := lit 0, hi := len (at_ "g" "x") }] }
def inG : List Stated := [.rel (lt (n "i") (len (n "g"))), .rel (lt (n "j") (len (at_ "g" "i"))), cellHi 5]
def grid (m : Nat) : St := times m "g" [.index "vi", .index "vj", .field "lo"] (base inG)
#skip derived (grid 1) (cellHi 5)
#skip derived (grid 2) (cellHi 5)
#skip !derived (grid 2) (cellHi 4)
def rowOf (m : Nat) : St := (grid m).applyAll [.read "vrow" "g" [.index "vi"], .declare "t" "t" "vrow" "t0"]
-- `let t = g[i];` holds what the clause over `g` says of its row (#2093).
#skip limit (rowOf 1) (hU "t" 5)
#skip !derived (rowOf 2) (hU "t" 4)

/-! A variant's field. -/
def pays (z : Int) : Stated := all "k" (len (n "ops")) (le (Payloads.bc (at_ "ops" "k")) (lit z)) [.isV (at_ "ops" "k") false "Branch"]
def paid (m : Nat) (f : String) : St := times m "ops" [.index "vi", .payload "Branch" f] (base [pays 5, Payloads.branch (at_ "ops" "i")])
#skip derived (paid 2 "t") (pays 5)
#skip !derived (paid 2 "t") (pays 4)
#skip !derived (paid 2 "c") (pays 5)

/-! Through a choice of two arrays, and through a parameter. -/
def to' (x : String) : List (Act stSetting) := [.form s!"r{x}" x [] (.ref (.arr .pair)) none, .declare "r" "r" s!"r{x}" s!"r at {x}"]
def either (reqs : List Stated) : St := (ite (base reqs) (to' "ws") (to' "us")).applyAll [.read "vr" "r" []]
def viaR (z : Int) : Stated := all "k" (len (deref "r")) (le (hi (.index (deref "r") (n "k"))) (lit z))
#skip derived (either [bound, hU "us" 5]) (viaR 5)
#skip !derived (beside 2 (either [bound, hU "us" 6])) (viaR 5)
def param (m : Nat) (step : Nat → St → St) : St := (List.range m).foldl (fun st i => iff i (step i) id st)
  ((stateAtEntry stSetting { sig ([("q", .ref (.arr .pair), true), ("m", u64, false), ("i", u64, false)] ++ flags.map (fun x => (x, u64, false)))
    [.rel (lt (n "i") (len (deref "q"))), Forwarded.every hi 5] with fn := "setSecond" }).applyAll
   (small ++ [.read "vi" "i" [], .lit "one" (u 9) u64, .form "re" "q^" [.index "vi"] (.ref .pair) none]))
def pw (i : Nat) (st : St) : St := st.applyAll [.write "q^" [.index "vi", .field "lo"] (.value "one") s!"q{i}"]
def same (f : Term → Term) : Stated := all "a" (len (deref "q")) (eq (f (Forwarded.item "a")) (.entry (f (Forwarded.item "a"))))
#skip derived (param 1 pw) (Forwarded.every hi 5)
#skip derived (param 2 pw) (Forwarded.every hi 5)
#skip derived (param 2 pw) (same hi)
#skip !derived (param 2 pw) (same lo)

/-! Reads that name no binder beside one that does. -/
def least : Stated := eachW (le (h (n "i")) (h (n "k")))
#skip derived (beside 1 (base [least])) least
#skip derived (beside 2 (base [least])) least
#skip !derived (beside 2 (base [least])) (eachW (lt (h (n "i")) (h (n "k"))))
def least0 : Stated := eachW (le (h (lit 0)) (h (n "k")))
#skip derived (beside 2 (base [least0])) least0
#skip derived (beside 2 (base [least0])) (.rel (le (h (lit 0)) (h (n "i"))))
#skip !derived (beside 2 (base [least0])) (.rel (lt (h (lit 0)) (h (n "i"))))
def rel2 (op : Cmp) : Stated := eachW (.cmp op (l (n "k")) (h (n "k")))
#skip !derived (beside 2 (base [rel2 .lt])) (rel2 .lt)
#skip derived (secret 2 (base [rel2 .lt])) (rel2 .lt)
def shifted (op : Cmp := .le) : Stated := eachW (.cmp op (h (n "k")) (h (.add (n "k") (lit 1)))) [lt (.add (n "k") (lit 1)) (len (n "ws"))]
#skip !derived (beside 2 (base [shifted])) (shifted .lt)

/-! Without a step the same clauses are derived, and through the chosen array after one. -/
#skip derived (base [inside, inverse]) (back)
#skip ObligationProblem.derives (base [inside]) (owed (h (h (n "k"))))
#skip derived (base [ifLo 3]) (ifLo 3)
#skip derived (base [shifted]) shifted
def viaRi (z : Int) : Stated := .rel (le (hi (.index (deref "r") (n "i"))) (lit z))
def eitherI (z : Int) : St := either [bound, hU "us" z, .rel (lt (n "i") (len (n "us")))]
#skip derived (beside 1 (eitherI 6)) (viaR 6)
def thru (m : Nat) (st : St) : St := (List.range m).foldl (fun st i => iff i (acts [.through "vr" [.index "vi", .field "lo"] (.value "one") s!"g{i}"]) id st) st
#skip derived (thru 2 (eitherI 5)) bound
#skip !derived (thru 2 (eitherI 5)) (viaRi 4)
#skip derived ((eitherI 5).applyAll [.through "vr" [.index "vi", .field "lo"] (.value "one") "g0"]) (viaR 5)
#skip derived (loop' "L" "lo" [] (eitherI 5)) (viaR 5)

end Ranges

end KeptFactsCornersTesting

namespace Probe2093

open Kernel RelProbe StateProbe
open DerivedObligations (le lt ge at_)
open DerivedObligationsTesting (eq lo hi all small ite)
open ObligationProblem (VerKey Key Env)

def aff (e : Der.Affine) : String :=
  let ts := e.coeffs.map fun (a, c) => (if c == 1 then "" else s!"{c}*") ++ s!"a{a}"
  "+".intercalate (if e.const == 0 && !ts.isEmpty then ts else ts ++ [toString e.const])
def step : Der.Step → String
  | .sel l => s!".{l}"
  | .sub e => s!"[{aff e}]"
def path (p : List Der.Step) : String := String.join (p.map step)
def lit' : Der.Lit → String
  | .le e => s!"{aff e}<=0"
  | .eq e => s!"{aff e}==0"
  | .ne e => s!"{aff e}!=0"
  | .excl e s => s!"{aff e} notin {s}"
  | .inSet e s => s!"{aff e} in {s}"
  | .dom k es b => s!"dom{k}({es.map aff}) {b}"
  | .same v p v' p' b => s!"same v{v}{path p} v{v'}{path p'} {b}"
  | .band a b => s!"({lit' a} & {lit' b})"
  | .bor a b => s!"({lit' a} | {lit' b})"
  | .bxor a b => s!"({lit' a} ^ {lit' b})"
  | .bnot a => s!"!{lit' a}"
def lits (ls : List Der.Lit) : String := ", ".intercalate (ls.map lit')
def key : Key → String
  | .read v p => s!"v{v}{path p}"
  | .term _ => "term"
  | .made _ => "made"
  | .join j => s!"join {j}"
  | .select x => s!"select {x}"
  | .ex x => s!"ex {x}"
  | .holds l => s!"holds {lit' l}"
  | .cond _ => "cond"
def wval : Der.WVal → String
  | .read v p => s!"v{v}{path p}"
  | _ => "value"
def def' : Der.VerDef → String
  | .write old p w => s!"write v{old}{path p} := {wval w}"
  | .joined j vs => s!"joined a{j} {vs}"
  | .kept old ch _ => s!"kept v{old} but {ch.length}"
def schema (s : Der.Schema) : String :=
  s!"for {s.vars.map fun w => s!"a{w.atom} in {aff w.lo}..{(w.hi.map aff).getD "-"}"} if [{lits s.guards}] under [{lits s.cond}] reads {s.reads.map fun r => s!"a{r.atom}=v{r.ver}{path r.path}"}: {s.concls.map fun c => s!"{lit' c.1} needs [{lits c.2}]"}"

def lines {σ : StateSetting} (E : Env σ) (p : Der.Problem) : List String :=
  [s!"typed {E.typed} made {E.made}", s!"labels {E.labels.length}: {repr E.labels}"] ++
  (E.vers.zipIdx.map fun (k, i) => s!"v{i} = {repr k}") ++
  (E.keys.zipIdx.map fun (k, i) => s!"a{i} = {key k}") ++
  (p.vers.map fun (i, d) => s!"def v{i} {def' d}") ++
  (p.facts.map fun (c, l) => s!"fact [{lits c}] {lit' l}") ++
  (p.bounds.map fun l => s!"bound {lit' l}") ++
  (p.ranges.map fun (a, l, h) => s!"range a{a} {l}..{h}") ++
  (p.schemas.map fun s => s!"schema {schema s}") ++
  (p.joins.map fun j => s!"join a{j.sel} {j.cases.map lits}") ++
  [match p.goal with
    | .rel l => s!"goal {lit' l}"
    | .clause s => s!"goal {schema s}"]

/-- The problem `derivesStated` asks of a clause, as `derivesValues` makes it. -/
def show' {σ : StateSetting} (name : String) (st : State σ) (g : Stated) (hs : List Stated := []) : String :=
  let us := (hs ++ [g]).flatMap Stated.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion st) (some us)
  let body := match hs.mapM (Stated.checkedValues σ m · []), g.checkedValues σ m [] with
    | some hs', some g' =>
      let typed := ObligationProblem.mappedTyped st t m us
      let made := ObligationProblem.mappedMade m us
      let facts := t.facts ++ (hs'.filter Stated.isRel).map ObligationProblem.premise
      let E := ObligationProblem.envOf t typed made facts hs' false g'
      match ObligationProblem.problemOf t typed [] false g' hs' made with
      | some p => lines E p
      | none => [s!"no problem, typed {typed} made {made}", s!"sound {E.sound}"] ++
          (E.vers.zipIdx.map fun (k, i) => s!"v{i} = {repr k}")
    | _, _ => ["no values"]
  "\n".intercalate (s!"=== {name}: {ObligationProblem.derivesStated st hs [] g}" :: body)

open KeptFactsTesting KeptFactsCornersTesting

#eval IO.println <| show' "los" (TwoTargets.params .pair TwoTargets.los) (.rel (eq (lo (deref "r")) (lit 6)))
#eval IO.println <| show' "wholeWrite" (Chains.wholeOnly.applyAll [.write "t" [.field "secret"] (.value "one") "t5"]) (Chains.atMost (hi (n "t")) 8)
#eval IO.println <| show' "whole0" (Chains.whole 0) (Chains.atMost (hi (n "t")) 8)
#eval IO.println <| show' "distinct" (Ranges.beside 1 (Ranges.base [Ranges.inside, Ranges.inverse])) Ranges.distinct
#eval IO.println <| show' "distinct0" (Ranges.base [Ranges.inside, Ranges.inverse]) Ranges.distinct
#eval IO.println <| show' "ifLo" (Ranges.secret 1 (Ranges.base [Ranges.ifLo 3])) (Ranges.ifLo 3)
#eval IO.println <| show' "ifLoWritten" ((Ranges.base [Ranges.ifLo 3]).applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "wsx"]) (Ranges.ifLo 3)
#eval IO.println <| show' "rowOf0" (Ranges.rowOf 0) (Ranges.hU "t" 5)
#eval IO.println <| show' "rowOf1" (Ranges.rowOf 1) (Ranges.hU "t" 5)
#eval IO.println <| show' "owedInside" (Ranges.beside 1 (Ranges.base [Ranges.inside]))
  (.range { name := "", binders := [{ var := "k", lo := lit 0, hi := len (n "ws") }], guards := [], concl := [.paired (Ranges.h (Ranges.h (n "k"))) (Ranges.h (Ranges.h (n "k")))] })
#eval IO.println <| show' "rowSet" (Rows.set Rows.rowSet) (is (Rows.cell "a" "c") 6)
#eval IO.println <| show' "written" Run.written (.rel (le (.index (n "xs") (.add (lit 2) (n "k"))) (lit 1)))
#eval IO.println <| show' "ringRows" (Run.nestedRows Run.ringRows) (.rel (eq (Run.row "j" 3) (lit 5)))
#eval IO.println <| show' "calls" Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))

/-- Which of the cases that wait for the new forms are derived. -/
def answers : List (String × Bool) :=
  let d {σ : StateSetting} (st : State σ) (g : Stated) := DerivedObligationsTesting.derived st g
  [("los", d (TwoTargets.params .pair TwoTargets.los) (.rel (eq (lo (deref "r")) (lit 6)))),
   ("whole0", d (Chains.whole 0) (Chains.atMost (hi (n "t")) 8)),
   ("whole1", d (Chains.whole 1) (Chains.atMost (hi (n "t")) 8)),
   ("whole2", d (Chains.whole 2) (Chains.atMost (hi (n "t")) 8)),
   ("distinct0", d (Ranges.base [Ranges.inside, Ranges.inverse]) Ranges.distinct),
   ("distinct1", d (Ranges.beside 1 (Ranges.base [Ranges.inside, Ranges.inverse])) Ranges.distinct),
   ("distinct2", d (Ranges.beside 2 (Ranges.base [Ranges.inside, Ranges.inverse])) Ranges.distinct),
   ("ifLoSecret", d (Ranges.secret 1 (Ranges.base [Ranges.ifLo 3])) (Ranges.ifLo 3)),
   ("ifLoBeside", d (Ranges.beside 1 (Ranges.base [Ranges.ifLo 3])) (Ranges.ifLo 3)),
   ("ifLoWritten", d ((Ranges.base [Ranges.ifLo 3]).applyAll [.write "ws" [.index "vi", .field "lo"] (.value "one") "wsx"]) (Ranges.ifLo 3)),
   ("rowOf0", d (Ranges.rowOf 0) (Ranges.hU "t" 5)), ("rowOf1", d (Ranges.rowOf 1) (Ranges.hU "t" 5)),
   ("rowSet", d (Rows.set Rows.rowSet) (is (Rows.cell "a" "c") 6)),
   ("calls5", d Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 5)))),
   ("callsEvery5", d Chains.calls (Elements.every lo 5)),
   ("calls4", d Chains.calls (.rel (le (lo (at_ "ws" "i")) (lit 4))))]
#eval IO.println (toString answers)

/-- The clause `derivesWhereRead` asks of each conclusion, and what its parts answer. -/
def whereShown (name : String) (st : St) (g : Stated) : IO Unit := do
  match g with
  | .rel _ => pure ()
  | .range c =>
    let us := ([Stated.range c]).flatMap Stated.readUses
    for r in c.concl do
      let ask := ObligationProblem.asks st us []
      let w := ObligationProblem.whereRead st us ask c r
      let ts := ObligationProblem.distinctTerms (c.guards.flatMap Rel.reads ++ r.reads)
      let gs := c.guards ++ ts.flatMap ObligationProblem.definedGuards
      IO.println s!"### {name}: guards {w.guards.length} of which {gs.length}, terms {ts.length}, sourced {(Stated.range w).readUses.all (ObligationProblem.sourced st us)}, held {ObligationProblem.derivesHeld st [] (.range w)}"
      for t in ts do
        match t with
        | .index b i =>
          IO.println s!"  index: base {(ObligationProblem.heldType st us ask c.binders gs b).isSome} low {ask [] (ObligationProblem.inScope c.binders gs (.cmp .le (.lit 64 false 0) i))} high {ask (ObligationProblem.knownAt c.binders gs [.paired (.measure b "len") (.measure b "len")]) (ObligationProblem.inScope c.binders gs (.cmp .lt i (.measure b "len")))} plain {ask [] (ObligationProblem.inScope c.binders gs (.cmp .lt i (.measure b "len")))}"
          IO.println (show' s!"{name} high" st (ObligationProblem.inScope c.binders gs (.cmp .lt i (.measure b "len"))))
        | _ => pure ()
      IO.println (show' s!"{name} asked" st (.range w))
open Parameter in
#eval whereShown "below2" (on (.arr u64) [four, upto 3]) (below2 3)
open Parameter in
#eval whereShown "guardRead" (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)] 5)

#eval IO.println s!"second case: accepts {secondCaseDecision.accepts} unread {secondCaseDecision.unreadableContracts.length} without {secondCaseUnboundDecision.accepts}"

end Probe2093
