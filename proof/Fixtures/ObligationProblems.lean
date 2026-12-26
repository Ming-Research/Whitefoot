import Fixtures.States
import Fixtures.SourcedReads

/-!
# What a problem of the derivation needs from a state (#1205)

Two groups of `#guard`s over states part L8's rules make.

The first shows obligations DER-1 derives by a definition of the state: a
length a relation states is the length a step reads, and a field of a value a
construction made is the value given for that field. Each has a control the
derivation refuses, the nearest bound, which is false at the arrival.

The second shows a frame that `ModelsUnder` admits, in which every read of the
obligation reaches a value (`frameReads`), and in which an invariant the loop
header's state holds as a fact is false, since the reference the loop binds
again refers to a place its summary does not name. `DerivesSound` takes
`FrameSources`, which is false of that frame and true of the frame of an
arrival, in which the invariant holds.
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
  [.measureAt "k" "xs" [] "len", .declare "m" "m" "k" "m0"]
def a : ArrivalAt stSetting := arrive [("xs", .owned (arrV [1, 2])), ("m", o 2)]
def v : SValuation := witness a [("entry xs", arrV [1, 2])]

#guard st.WellFormed && covered st a v
#guard true_ (pointFrame stSetting st v a) (atMost (n "m") 8)
#guard derives st (owes (atMost (len (n "xs")) 8))
#guard derives st (owes (atMost (n "m") 8))
-- The control: one less is not derived, and at a length of 8 it is false.
def full : ArrivalAt stSetting := arrive [("xs", .owned (arrV [1, 2, 3, 4, 5, 6, 7, 8])), ("m", o 8)]
def vfull : SValuation := witness full [("entry xs", arrV [1, 2, 3, 4, 5, 6, 7, 8])]
#guard covered st full vfull && !true_ (pointFrame stSetting st vfull full) (atMost (n "m") 7)
#guard !derives st (owes (atMost (n "m") 7))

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
#guard derives st (owes (atLeast (n "x") 5))
#guard derives st (owes (atLeast (.field (n "w") "lo") 5))
-- The control: at least 7 is false of the field, and not derived.
#guard !true_ (pointFrame stSetting st v a) (atLeast (.field (n "w") "lo") 7)
#guard !derives st (owes (atLeast (.field (n "w") "lo") 7))

end Construction

/-! ## A reference a loop rebinds: its summary names `t`, the frame holds `z`

`r = &t` before a loop with the invariant `r^ >= 5`. At the header `r` holds
its summary, whose content is the valuation's own where it is the place the
summary names. -/

namespace Rebound

def goal : Stated := atLeast (deref "r") 5
def entering : St := (stateAtEntry stSetting (sig [])).applyAll
  [.lit "T" (u 7) u64, .declare "t" "t" "T" "t0", .form "rt" "t" [] (.ref u64) none, .declare "r" "r" "rt" "r0"]
def h : HeaderInfo :=
  { name := "L", writes := [], summaries := [("r", [{ root := "t", steps := [] }])],
    invariants := [.rel "low" (.cmp .ge (deref "r") (lit 5))] }
/-- The base batch is true on entering: `t` holds 7. -/
def given : St → Obligation → Bool := derives
def hdr : St := header stSetting given entering h

def a : ArrivalAt stSetting :=
  { arrive [("t", o 7), ("r", .ref (pl "t")), ("z", o 3)] with history := [rootOf "r"] }
def v : SValuation := h.withSummaries entering a (witness a [])

/-- The arrival's valuation and frame with `r` referring to `z`, which the
summary does not name. -/
def moved : SValuation :=
  { v with own := fun x => if x == h.summaryName "r" then some (.ref (pl "z")) else v.own x }
def elsewhere : RelFrame stSetting.toRelSetting :=
  let s := storeOf [("t", o 7), ("r", .ref (pl "z")), ("z", o 3)]
  { entry := s, now := s, history := [rootOf "r"],
    roots := [entryOf "t" u64 (o 7), entryOf "r" (.ref u64) (.ref (pl "z"))] }

#guard h.formedIn entering [entering]
#guard hdr.WellFormed
#guard (headerRejection given h none entering [entering]).isNone
-- The invariant is a fact of the header's state.
#guard hdr.facts.any (·.source == .header)
#guard covered hdr a v && true_ (pointFrame stSetting hdr v a) goal
-- The header's summary gives a reference that lies elsewhere no content, so the
-- state does not describe that frame.
#guard !(modelsProblems hdr elsewhere moved).isEmpty
#guard frameReads stSetting elsewhere (owes goal).rootReads
#guard !true_ elsewhere goal
-- The read's reference points where the header's summary records in the
-- arrival's frame, and not in the other.
def reads : List ReadUse := (owes goal).readUses
#guard reads.any fun u => (SourcedReads.recorded hdr u).isSome
#guard SourcedReads.formalsPlaced hdr v &&
  (SourcedReads.unsourced stSetting hdr v (pointFrame stSetting hdr v a) reads).isEmpty
#guard reads.all (SourcedReads.available stSetting elsewhere) &&
  !(SourcedReads.unsourced stSetting hdr moved elsewhere reads).isEmpty
example : FrameSources stSetting hdr v (pointFrame stSetting hdr v a) reads :=
  SourcedReads.frameSources_of_unsourced (by decide +kernel) (by decide +kernel)

end Rebound

end ObligationProblems
