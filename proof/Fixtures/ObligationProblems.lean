import Fixtures.States

/-!
# What a problem of the derivation needs from a state (#1205)

Two groups of `#guard`s over states part L8's rules make.

The first shows obligations DER-1 derives that `IntervalTheory.derives`, the
stand-in for the derivation, does not: a length a relation states and the
length a step reads are two unrelated values to it, and so are a field of a
value a construction made and the value given for that field. Each has a
control, the nearest obligation it derives.

The second shows frames that `ModelsUnder` admits, in which every read of the
obligation reaches a value (`frameReads`), and in which what is derived is
false: `DerivesSound` asks nothing of where a reference's target lies, so no
derivation that uses a fact about a referent meets it. Each is paired with the
frame of an arrival, in which the obligation holds.
-/

namespace ObligationProblems

open Kernel RelProbe StateProbe

def owes (s : Stated) : Obligation := .holds .localInvariant 0 s none
def atMost (t : Term) (k : Int) : Stated := .rel (.cmp .le t (lit k))
def atLeast (t : Term) (k : Int) : Stated := .rel (.cmp .ge t (lit k))
def true_ (f : RelFrame stSetting.toRelSetting) (s : Stated) : Bool := decideStated stSetting.toRelSetting f s

/-! ## A length: `f(xs: [u64]) requires xs.len <= 8`, then `m = xs.len` -/

namespace Length

def st : St := (stateAtEntry stSetting (sig [("xs", .arr u64, false)] [atMost (len (n "xs")) 8])).applyAll
  [.read "vxs" "xs" [], .measure "k" "vxs" "len", .declare "m" "m" "k" "m0"]
def a : ArrivalAt stSetting := arrive [("xs", .owned (arrV [1, 2])), ("m", o 2)]
def v : SValuation := witness a [("entry xs", arrV [1, 2])]

#guard st.WellFormed && covered st a v
#guard true_ (pointFrame stSetting st v a) (atMost (n "m") 8)
-- The control: the requirement itself is derived.
#guard derives st (owes (atMost (len (n "xs")) 8))
-- The stand-in does not derive it of the length read.
#guard !derives st (owes (atMost (n "m") 8))

end Length

/-! ## A construction: `w = Pair(lo: 6, hi: 7, secret: 0)`, then `w.lo >= 5` -/

namespace Construction

def st : St := (stateAtEntry stSetting (sig [])).applyAll
  [.lit "a" (u 6) u64, .lit "b" (u 7) u64, .lit "c" (u 0) u64,
   .construct "p" 0 [(.field "lo", "a"), (.field "hi", "b"), (.field "secret", "c")] .pair,
   .declare "w" "w" "p" "w0", .declare "x" "x" "a" "x0"]
def a : ArrivalAt stSetting := arrive [("w", .owned (pairV 6 7 0)), ("x", o 6)]
def v : SValuation := witness a []

#guard st.WellFormed && covered st a v
#guard true_ (pointFrame stSetting st v a) (atLeast (.field (n "w") "lo") 5)
-- The control: the value given for the field is derived to be at least 5.
#guard derives st (owes (atLeast (n "x") 5))
-- The stand-in does not derive it of the field.
#guard !derives st (owes (atLeast (.field (n "w") "lo") 5))

end Construction

/-! ## A parameter's referent with no place: `f(x: &u64) requires x^ >= 5` -/

namespace Unplaced

def goal : Stated := atLeast (deref "x") 5
def st : St := stateAtEntry stSetting (sig [("x", .ref u64, true)] [goal])

/-- `x` refers to a place that holds `z`; the version of `x^` at entry holds 7. -/
def frameWith (z : Int) : RelFrame stSetting.toRelSetting :=
  let s := storeOf [("x", .ref (pl "x^")), ("x^", o z)]
  { entry := s, now := s, history := [rootOf "x"], roots := [entryOf "x" (.ref u64) (.ref (pl "x^"))] }
def valuation (placed : Bool) : SValuation :=
  { base := fun x => if x == "entry x^" then some (u 7) else none,
    own := fun x => if x == "entry x" || x == "&x" then some (.ref (pl "x^")) else none,
    took := fun _ => none, place := fun r => if placed then some (pl r) else none }

#guard st.WellFormed && derives st (owes goal)
#guard (modelsProblems st (frameWith 3) (valuation false)).isEmpty
#guard frameReads stSetting (frameWith 3) (owes goal).rootReads
#guard !true_ (frameWith 3) goal
-- With the places given, the state does not describe that frame, and it
-- describes the one whose store holds what the version does.
#guard !(modelsProblems st (frameWith 3) (valuation true)).isEmpty
#guard (modelsProblems st (frameWith 7) (valuation true)).isEmpty && true_ (frameWith 7) goal

end Unplaced

/-! ## A reference a loop rebinds: its summary names `t`, the frame holds `z`

`r = &t` before a loop with the invariant `r^ >= 5`. At the header `r` holds
its summary, whose content is the valuation's own. -/

namespace Rebound

def goal : Stated := atLeast (deref "r") 5
def entering : St := (stateAtEntry stSetting (sig [])).applyAll
  [.lit "T" (u 7) u64, .declare "t" "t" "T" "t0", .form "rt" "t" [] (.ref u64) none, .declare "r" "r" "rt" "r0"]
def h : HeaderInfo :=
  { name := "L", writes := [], summaries := [("r", [{ cond := [], root := "t", ver := "t0", path := [] }])],
    invariants := [.rel "low" (.cmp .ge (deref "r") (lit 5))] }
def hdr : St := header stSetting derives entering h

def a : ArrivalAt stSetting :=
  { arrive [("t", o 7), ("r", .ref (pl "t")), ("z", o 3)] with history := [rootOf "r"] }
def v : SValuation := h.withSummaries entering entering a (witness a [])

/-- The arrival's valuation and frame with `r` referring to `z`, which the
summary does not name. -/
def moved : SValuation :=
  { v with own := fun x => if x == h.summaryName "r" then some (.ref (pl "z")) else v.own x }
def elsewhere : RelFrame stSetting.toRelSetting :=
  let s := storeOf [("t", o 7), ("r", .ref (pl "z")), ("z", o 3)]
  { entry := s, now := s, history := [rootOf "r"],
    roots := [entryOf "t" u64 (o 7), entryOf "r" (.ref u64) (.ref (pl "z"))] }

#guard h.formedIn entering [] && hdr.WellFormed && derives hdr (owes goal)
#guard covered hdr a v && true_ (pointFrame stSetting hdr v a) goal
#guard (modelsProblems hdr elsewhere moved).isEmpty
#guard frameReads stSetting elsewhere (owes goal).rootReads
#guard !true_ elsewhere goal

end Rebound

end ObligationProblems
