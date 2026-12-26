import Fixtures.HeaderFactsTesting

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
-- Clauses that read `a^.lo` alone say nothing of the whole of `a^`, which is
-- what `r^` reads (#2093).
#guard limit (params .pair los) (.rel (eq (lo (deref "r")) (lit 6)))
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

/-- `set ws = other;` between the two replaces every element. -/
def replaced : St := callContinuation stSetting
  (before.applyAll [.own "other" (.arr .pair), .write "ws" [] (.value "other") "ws1"]) (call "bump" "p" "re" .pair)
#guard replaced.WellFormed && !derived replaced (.rel (eq (lo (at_ "ws" "j")) (lit 6)))

/-- `if m < 10 { set ws = other; }` between the two. -/
def replacedOnce : St := callContinuation stSetting
  (ite ((stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false), ("m", u64, false)] known)).applyAll
      ([.read "vi" "i" [], .form "re" "ws" [.index "vi"] (.ref .pair) none] ++ small))
    [.own "other" (.arr .pair), .write "ws" [] (.value "other") "ws1"] []) (call "bump" "p" "re" .pair)
#guard replacedOnce.WellFormed && !derived replacedOnce (.rel (eq (lo (at_ "ws" "j")) (lit 6)))

/-- A loop between the two, whose body changes the place `c` of `ws`. The call
runs on the state at its header. -/
def afterLoop (c : ChangedPlace) : St :=
  callContinuation stSetting (HeaderFactsTesting.headed before [("ws", c)]) (call "bump" "p" "re" .pair)
#guard derived (afterLoop { path := [.index "*", .field "hi"] }) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard !derived (afterLoop { path := [.index "*", .field "hi"] }) (.rel (eq (lo (at_ "ws" "i")) (lit 6)))
#guard (afterLoop { path := [] }).WellFormed && !derived (afterLoop { path := [] }) (.rel (eq (lo (at_ "ws" "j")) (lit 6)))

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
-- The reference is not followed past a change of any measure of the container. A
-- plain window's lookup reads no capacity.
#guard limit (inWindow .plain (loop .plain (word "cap") false)) element
#guard limit (inWindow .plain (loop .plain (word "cap") false)) length
-- It reads the length only to refuse a subscript (#2074).
#guard limit (inWindow .plain (loop .plain (word "len") true)) element
#guard !derived (inWindow .plain (loop .plain (word "len") true)) own
#guard !derived (inWindow .plain (loop .plain (word "len") false)) length

/-- `set w = v;`, which gives a ring another start. -/
def replace : List (Act (win .ring)) := [.write "w" [] (.value "vv") "w1"]
def swapped (st : State (win .ring)) : State (win .ring) := st.applyAll replace
#guard derived (inWindow .ring swapped false) element
#guard !derived (inWindow .ring swapped) element
/-- `if m < 10 { set w = v; }`. -/
def swappedOnce (st : State (win .ring)) : State (win .ring) :=
  join (win .ring) "J" st [st.applyAll (.branch "small" true "then" :: replace), st.applyAll [.branch "small" false "else"]]
#guard derived (inWindow .ring swappedOnce false) element
#guard !derived (inWindow .ring swappedOnce) element

/-- A struct of two windows, `ws` and `log`. -/
def twoRel : RelSetting :=
  { HeaderFactsTesting.Windows.rel .plain with
    field := fun (t : T) f => match t, f with
      | .pair, "ws" => some (0, T.arr u64)
      | .pair, "log" => some (1, T.arr u64)
      | _, _ => none }
def twoWindows : StateSetting :=
  { win .plain with
    toRelSetting := twoRel
    partSteps := fun (t : T) => match t with
      | .pair => [(.field "ws", T.arr u64), (.field "log", T.arr u64)]
      | _ => []
    theoryContra := ObligationProblem.contra twoRel
    theorySup := ObligationProblem.sup twoRel }
def ws : Term := .field (n "s") "ws"
/-- `let r = &s.ws[i];`, the header of a loop that changes the places `cs` of `s`,
then `setSecond(q: r);` where `calls`. -/
def besideLoop (cs : List ChangedPlace) (calls := true) : State twoWindows :=
  let st := header twoWindows (fun _ _ => false) ((stateAtEntry twoWindows
    { fn := "f", ctx := {}, params := [("s", T.pair, false), ("i", u64, false), ("j", u64, false)]
      contract := { params := ["s", "i", "j"], result := "result", ensures := [],
                    requires := [.rel (lt (n "i") (len ws)), .rel (lt (n "j") (len ws)), .rel (.cmp .ne (n "i") (n "j")),
                      .rel (eq (.index ws (n "j")) (lit 5)), .rel (eq (.index ws (n "i")) (lit 5)),
                      .rel (eq (len ws) (lit 2))] } }).applyAll
    [.read "vi" "i" [], .form "re" "s" [.field "ws", .index "vi"] (.ref u64) none])
    { name := "L", writes := cs.map fun c => ("s", c) }
  if !calls then st else callContinuation twoWindows st
    { callee := "setSecond", values := [], refs := [("q", "re")], ctx := { params := [("q", .ref u64)], written := ["q"] },
      contract := { params := ["q"], result := "result", requires := [], ensures := [] },
      result := "got", resultTy := u64, site := "call" }
/-- `push(&s.log, x);`: a slot and the length of the other window. -/
def pushed : List ChangedPlace := [{ path := [.field "log", .index "*"] }, { path := [.field "log"], word := some "len" }]
/-- The length of some window at or below `R`. -/
def someLength (R : SPath) : List ChangedPlace := [{ path := [], word := some "len", above := some R }]
def besideFacts : List Stated := [.rel (eq (.index ws (n "j")) (lit 5)), .rel (eq (len ws) (lit 2))]
#guard [pushed, someLength [.field "log"]].all fun cs =>
  besideFacts.all (derived (besideLoop cs)) && derived (besideLoop cs false) (.rel (eq (.index ws (n "i")) (lit 5))) &&
    !derived (besideLoop cs) (.rel (eq (.index ws (n "i")) (lit 5)))
#guard [someLength [], [{ path := [.field "ws"] }]].all fun cs =>
  (besideLoop cs).WellFormed && besideFacts.all (!derived (besideLoop cs) ·)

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
#guard !derived (on (.arr u64) []) (all "k" (lit 4) (ge (.index (deref "v") (n "k")) (lit 0)))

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
#guard !derived (on (.arr u64) [four]) (nonneg (.add (n "k") (lit 1)))
#guard derived (on (.arr u64) [four]) (nonneg (n "k") [lt (n "k") (lit 4)] 9)
#guard !derived (on (.arr u64) [four]) (nonneg (n "k") [lt (n "k") (lit 5)] 9)

/-- `forall j in 0..4, i in 0..j: v^[i] <= v^[j]`, or the converse. -/
def sorted (converse := false) : Stated :=
  let a := Term.index (deref "v") (n "i")
  let b := Term.index (deref "v") (n "j")
  .range { name := "all", binders := [{ var := "j", lo := lit 0, hi := lit 4 }, { var := "i", lo := lit 0, hi := n "j" }],
           guards := [], concl := [if converse then le b a else le a b] }
#guard derived (on (.arr u64) [four, sorted]) sorted
#guard !derived (on (.arr u64) [four, sorted]) (sorted true)

/-- `forall k in 0..4, h in 0..k: v^[h] <= z`. No read has the subscript `k`, so
no instance of what is known of `v^[h]` under both variables is formed [DER-1]. -/
def below2 (z : Int) : Stated :=
  .range { name := "all", binders := [{ var := "k", lo := lit 0, hi := lit 4 }, { var := "h", lo := lit 0, hi := n "k" }],
           guards := [], concl := [le (.index (deref "v") (n "h")) (lit z)] }
#guard limit (on (.arr u64) [four, upto 3]) (below2 3)
#guard !derived (on (.arr u64) [four, upto 3]) (below2 2)

-- A binder with the reference's name takes it.
#guard !derived (on (.arr u64) [four, upto 3]) (all "v" (lit 4) (le (.index (deref "v") (n "v")) (lit 3)))

-- A read in a guard is defined by the binders alone.
#guard derived (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)])
#guard !derived (on (.arr u64) [four]) (nonneg (n "k") [le (.index (deref "v") (n "k")) (lit 9)] 5)

/-- `forall k in 0..4: p^[v^[k]] >= 0`, each `v^[k]` below 8 and `z` elements in `p^`. -/
def nested (z : Int) : St := stateAtEntry stSetting (sig [("v", .ref (.arr u64), true), ("p", .ref (.arr u64), true)]
  [four, .rel (ge (len (deref "p")) (lit z)), all "k" (lit 4) (lt (.index (deref "v") (n "k")) (lit 8))])
def through : Stated := all "k" (lit 4) (ge (.index (deref "p") (.index (deref "v") (n "k"))) (lit 0))
#guard derived (nested 8) through
#guard !derived (nested 7) through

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
  releaseAction _ := false
  word := u64
abbrev runs : StateSetting := { stSetting with rangeCells := some cells }

def entered (params : List (String × T × Bool)) (reqs : List Stated) : State runs := stateAtEntry runs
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
def through (st : State runs) (callee p ref : String) (values : List (String × String) := []) : State runs :=
  callContinuation runs st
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
def nestedRows : State runs := through ((entered [("rows", .arr (.arr u64), false), ("i", u64, false), ("j", u64, false)]
    [.rel (lt (n "i") (len (n "rows"))), .rel (lt (n "j") (len (n "rows"))), .rel (.cmp .ne (n "i") (n "j")),
     .rel (eq (len (at_ "rows" "i")) (lit 9)), .rel (eq (len (at_ "rows" "j")) (lit 9)),
     .rel (eq (row "i" 1) (lit 5)), .rel (eq (row "i" 3) (lit 5)), .rel (eq (row "j" 3) (lit 5))]).applyAll
  [.read "vi" "i" [], .lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64,
   .formRange "rs" "rn" "rows" [.index "vi"] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3)])
  "setSecond" "q" "rs"
#guard derived nestedRows (.rel (eq (row "i" 1) (lit 5)))
#guard derived nestedRows (.rel (eq (row "j" 3) (lit 5)))
#guard derived nestedRows (.rel (eq (len (at_ "rows" "i")) (lit 9)))
#guard !derived nestedRows (.rel (eq (row "i" 3) (lit 5)))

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
-- Two reads of one range are two copies of its elements, which nothing equates,
-- so a requirement on an element is not known of a later read.
#guard limit (parameter below) (.rel (le item (lit 5)))

end Run

end KeptFactsTesting
