import Fixtures.DerivedObligationsTesting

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
a header version lies between. The second invariant is not kept by the body. The
bounds are invariants too, since a header version's length is one of its own
here (#1939). -/
def head : St := header stSetting ObligationProblem.derives before
  { name := "L", writes := [("ws", { path := [.index "*", .field "lo"] })],
    invariants := [.rel "other" (eq (lo (at_ "ws" "j")) (lit 6)), .rel "own" (eq (lo (at_ "ws" "i")) (lit 6)),
      .rel "field" (eq (hi (at_ "ws" "i")) (lit 7)), .rel "i" (lt (n "i") (len (n "ws"))),
      .rel "j" (lt (n "j") (len (n "ws")))] }
#guard derived head (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
def inLoop : St := callContinuation stSetting head (call "bump" "p" "re" .pair)
#guard derived inLoop (.rel (eq (lo (at_ "ws" "j")) (lit 6)))
#guard derived inLoop (.rel (eq (hi (at_ "ws" "i")) (lit 7)))
#guard !derived inLoop (.rel (eq (lo (at_ "ws" "i")) (lit 6)))

/-- `set ws = other;` between the two replaces every element. -/
def replaced : St := callContinuation stSetting
  (before.applyAll [.own "other" (.arr .pair), .write "ws" [] (.value "other") "ws1"]) (call "bump" "p" "re" .pair)
#guard replaced.WellFormed && !derived replaced (.rel (eq (lo (at_ "ws" "j")) (lit 6)))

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

end Parameter

/-! ## A reference to a run of elements

What the elements of the run are is said neither by the state nor by what
`DerivesSound` takes, so nothing outside the run is known to be kept, and
nothing in it to hold a value. -/

namespace Run

/-- `let s = &xs[2..5];`, each element of `xs` at most 5. -/
def cut : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false), ("k", u64, false)]
    [.rel (eq (len (n "xs")) (lit 9)), all "a" (len (n "xs")) (le (at_ "xs" "a") (lit 5)), .rel (lt (n "k") (lit 2))])).applyAll
  [.read "vk" "k" [], .lit "one" (u 1) u64, .lit "lo2" (u 2) u64, .lit "hi5" (u 5) u64,
   .formRange "rs" "rn" "xs" [] (.ref (.arr u64)) (.interval .contiguous "lo2" "hi5" none) (lit 3), .declare "s" "s" "rs" "s0"]
def element (z : Int) : Term := .index (n "xs") (lit z)
#guard derived cut (.rel (le (element 1) (lit 5)))

/-- `set s^[k] = 1;`. -/
def written : St := cut.applyAll [.through "rs" [.index "vk"] (.value "one") "xs1"]
#guard limit written (.rel (le (element 1) (lit 5)))
#guard limit written (.rel (le (element 3) (lit 5)))
#guard limit written (.rel (eq (len (n "xs")) (lit 9)))
#guard !derived written (.rel (le (element 3) (lit 1)))

/-- `setSecond(q: s);`. -/
def called : St := callContinuation stSetting cut (call "setSecond" "q" "rs" (.arr u64))
#guard limit called (.rel (le (element 1) (lit 5)))
#guard limit called (.rel (eq (len (n "xs")) (lit 9)))
#guard !derived called (.rel (le (element 3) (lit 5)))

/-- `v: &[u64]`, `requires i < v^.len`. -/
def parameter : St := Parameter.on (.arr u64) [.rel (lt (n "i") (len (deref "v")))] true
def item : Term := .index (deref "v") (n "i")
#guard parameter.WellFormed && !defined parameter item
#guard !defined (Parameter.on (.arr u64) [] true) item
#guard defined (Parameter.on (.arr u64) [.rel (lt (n "i") (len (deref "v")))]) item

end Run

end KeptFactsTesting
