import Fixtures.States

/-!
# Instances the statements of part L8 do not hold of as first written

Each section builds states and arrivals in which every hypothesis of one
statement of `Whitefoot/StateStatements.lean`, as part L8 first wrote it,
holds and its conclusion does not, or in which a hypothesis the statement
takes cannot be met by what it is about. The `#guard`s check the decidable
hypotheses and that the conclusion fails under the valuations an arrival
leaves open; a comment gives each remaining hypothesis and why it holds, and
why no other valuation makes the conclusion true.
`research/investigations/spec-redesign/LEAN-L8.md`, "The statements as first
written", names what each instance shows.

The sections that need `StateLaws` use the setting `cx`, in which each law
holds: its rows have no result fact and its measures none, its theory step
finds nothing contradictory and gives no supremum, its one carried clause is
`0 == 0`, and a value of an integer type lies in its range and a value of a
type with variants holds one of them.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

/-- Whether a value is a value of a type: an integer in its type's range, a
value of an enum holding one of its variants. -/
def cxTyped : Owned → T → Bool
  | .int b s z, .int b' s' => b == b' && s == s' && fits (.int b s) z
  | .agg _ t _, .bool => decide (t ≤ 1)
  | .agg _ t _, .insn => decide (t ≤ 2)
  | .agg _ _ _, .int _ _ => false
  | .agg _ _ _, _ => true
  | _, _ => false

/-- A setting in which `StateLaws` holds, a comparison row stating `cmp`. -/
def cxWith (cmp : String → Option Cmp) : StateSetting :=
  { toRelSetting := RelProbe.setting
    truth := T.bool
    typed := cxTyped
    range := tRange
    rowCmp := cmp
    rowTruth := fun _ => none
    rowFacts := fun _ _ _ => []
    apply := tApply
    measureFacts := fun _ _ _ _ => []
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := tRowWrites
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .eq (lit 0) (lit 0)))
    theoryContra := fun _ => false
    theorySup := fun _ _ => none }

/-- The setting of these instances, `<` stating its comparison. -/
def cx : StateSetting := cxWith tRowCmp

abbrev Cx := State cx

/-- An arrival, as `StateProbe.arrive` builds one. -/
def arriveCx (xs : List (String × Held)) (took : List (String × Nat) := [])
    (places : List (String × String) := []) : ArrivalAt cx :=
  { store := storeOf xs, entry := storeOf xs, history := ([] : List Root),
    place := fun r => some (pl ((places.lookup r).getD r)), took := fun j => took.lookup j }

/-- A valuation with an arrival's places and join choices. -/
def val (a : ArrivalAt cx) (base : List (String × Owned)) (own : List (String × Held) := []) : SValuation :=
  { base := fun x => base.lookup x, own := fun x => own.lookup x, took := a.took, place := a.place }

def probs (st : Cx) (a : ArrivalAt cx) (v : SValuation) : List String :=
  (checkCovers cx st a v (fun _ => "")).problems

def covers (st : Cx) (a : ArrivalAt cx) (v : SValuation) : Bool := (probs st a v).isEmpty

/-- Whether a root does not hold the content of its version. -/
def contentBad (st : Cx) (a : ArrivalAt cx) (v : SValuation) : Bool :=
  (probs st a v).any (·.startsWith "the root")

/-- Whether a fact whose condition holds is not true. -/
def factBad (st : Cx) (a : ArrivalAt cx) (v : SValuation) : Bool :=
  (probs st a v).any (·.startsWith "the fact")

def sigOf (params : List (String × T × Bool)) (reqs : List Stated := []) : EntrySig cx :=
  { fn := "f", params, contract := { params := params.map (·.1), result := "result", requires := reqs, ensures := [] },
    ctx := {} }

/-- The derivation that derives nothing, which is sound. -/
def never : Cx → Obligation → Bool := fun _ _ => false

def u8 : T := .int 8 false

/-! ## StepStaysCovered: a point its code's order leaves out

`statesOf` computes a state for the points `SymCode.order` lists. A code
whose order leaves out its entry point has a symbolic run there, the entry
of a function with no parameter and no requirement, and no state: the
conclusion asks for one. -/

namespace Order

/-- A code of one point, a function's entry, which its order leaves out. -/
inductive Code where
  | only

instance : SymCode Code Unit cx where
  into _ _ := .entry (sigOf [])
  order _ := []
  nextInputs _ _ := []
  formed _ _ := none

-- `SymRun.entry` gives a run at the point for every arrival whose entry
-- store is its store: the signature has no parameter and no requirement.
-- `HeadersAccepted` holds, the code having no header.
#guard (stateAt Code.only never ()).isNone

end Order

/-! ## SourceFactsHold: a content outside its type's range

STATE-2's type row holds of a value of its type. `Covers` does not say that
a root's content is a value of its version's type, and `ActTaken` asks of a
read only that the value it makes has a content. A root of type `u8` whose
place holds 300 is covered by its entry state; the read of it adds the fact
that it is at most 255. The root's content fixes the valuation. -/

namespace IllTypedRead

def st : Cx := stateAtEntry cx (sigOf [("b", u8, false)])
def a : ArrivalAt cx := arriveCx [("b", .owned (.int 8 false 300))]
def v : SValuation := val a [("entry b", .int 8 false 300)]
def st' : Cx := st.perform (.read "x" "b" [])

#guard covers st a v
#guard st'.nodes.all fun n => st.has n.name || (contentIn (evalAll cx v st') n.name).isSome
#guard factBad st' a v && !contentBad st' a v

end IllTypedRead

/-! ## SourceFactsHold: a version's name that is taken

`WriteKeepsCovered` takes that the version a write names is new;
`SourceFactsHold` takes nothing of the names an act makes. A binding whose
version's name an older version has gets that older version, whose content
is another value's. Both contents are literals, so no valuation helps. -/

namespace TakenVersion

def st : Cx := (stateAtEntry cx (sigOf [])).applyAll
  [.lit "one" (u 1) u64, .lit "two" (u 2) u64, .declare "x" "x" "one" "V"]
def a : ArrivalAt cx := arriveCx [("x", o 1)]
def v : SValuation := val a []
def after : Store := (a.store.put (pl "y") (contentIn (evalAll cx v st) (st.canon "two"))).getD a.store
def a' : ArrivalAt cx := { a with store := after }
def st' : Cx := st.perform (.declare "y" "y" "two" "V")

#guard covers st a v
-- `ActTaken`: the binding's value is put at its root's place.
#guard (a.store.put (pl "y") (contentIn (evalAll cx v st) (st.canon "two"))).isSome
#guard sameHeld (a'.store.get? (pl "y")) (some (o 2))
#guard st.has "V"
#guard contentBad st' a' v

end TakenVersion

/-! ## WriteKeepsCovered: a written value named by a name that stands for another

A transfer reads the written value's name through `State.canon`, and
`ActTaken` reads it as written (`WriteGives`). `x`, the read of a root whose
version holds the value `five`, is a name for `five` and no node, so
`ActTaken` holds of the write of `x` where the place is left holding no
value, while the state's new version holds 5. -/

namespace AliasWrite

def st : Cx := (stateAtEntry cx (sigOf [("r", u64, false)])).applyAll
  [.lit "five" (u 5) u64, .declare "s" "s" "five" "s0", .read "x" "s" []]
def a : ArrivalAt cx := arriveCx [("r", o 0), ("s", o 5)]
def v : SValuation := val a [("entry r", u 0)]
def after : Store := (a.store.put (pl "r") none).getD a.store
def a' : ArrivalAt cx := { a with store := after }
def st' : Cx := st.perform (.write "r" [] (.value "x") "r1")

#guard covers st a v
#guard st.canon "x" == "five" && !st.has "x"
#guard placeUnder cx st v "r" [] == some (pl "r")
-- `WriteGives`: what the write leaves is the content of `x`, which is none.
#guard (contentIn (evalAll cx v st) "x").isNone
#guard (a.store.put (pl "r") none).isSome
#guard !st.has "r1"
#guard contentBad st' a' v

end AliasWrite

/-! ## WriteKeepsCovered: two roots at one place

Nothing says that the places of two roots are apart. With `a` and `b` at one
place, a write of `a` leaves `b`'s root at its old version. The requirement
`b <= 3` is a fact of that version's value, so the valuation that keeps the
version's content fails the root, and the one that gives it the place's new
content fails the fact. -/

namespace SharedPlace

def st : Cx := (stateAtEntry cx (sigOf [("a", u64, false), ("b", u64, false)]
  [.rel (.cmp .le (n "b") (lit 3))])).applyAll [.lit "nine" (u 9) u64]
def a : ArrivalAt cx := arriveCx [("obj", o 1)] [] [("a", "obj"), ("b", "obj")]
def v : SValuation := val a [("entry a", u 1), ("entry b", u 1)]
def after : Store := (a.store.put (pl "obj") (some (o 9))).getD a.store
def a' : ArrivalAt cx := { a with store := after }
def st' : Cx := st.perform (.write "a" [] (.value "nine") "a1")
def v9 : SValuation := val a' [("entry a", u 1), ("entry b", u 9)]

#guard covers st a v
#guard placeUnder cx st v "a" [] == some (pl "obj")
#guard sameHeld (contentIn (evalAll cx v st) "nine") (some (o 9))
#guard (a.store.put (pl "obj") (some (o 9))).isSome
#guard contentBad st' a' v && !factBad st' a' v
#guard factBad st' a' v9 && !contentBad st' a' v9

end SharedPlace

/-! ## UninhabitedBodyDerivesAll: a fact over a name that is no value yet

A fact over a name the state has no value of has no truth value in any
frame, so the state is contradictory by `Contradictory`. A step that makes a
value of that name gives the fact one: the state after it has a valuation
that makes every fact true. -/

namespace DanglingName

def st : Cx := ({} : Cx).addFact "claim" [] (.rel (.cmp .eq (n "k") (lit 5))) .entry
def st' : Cx := st.applyAll [.lit "k" (u 5) u64]
def v : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }

def holdsAll (s : Cx) : Bool :=
  s.facts.all fun f =>
    decideStated cx.toRelSetting (frameOf cx s (evalAll cx v s) {} {} ([] : List Root)) f.stated

-- `k` is no node and no constant, so the fact reads no value in any frame
-- of the state, whatever the valuation and the stores.
#guard !st.has "k" && (cx.constant "k").isNone
#guard !holdsAll st
#guard holdsAll st'

end DanglingName

/-! ## JoinKeepsCovered: two inputs naming two values by one name

The statement takes nothing of how the inputs relate. Two inputs that each
make a literal named `t`, 1 in one and 2 in the other, are joined with the
first input's `t`, so the arrival that took the second input, which its
state covers, finds its root holding 2 where the joined version gives 1. -/

namespace MixedJoin

def fork : Cx := stateAtEntry cx (sigOf [])
def st0 : Cx := fork.applyAll [.lit "t" (u 1) u64, .declare "x" "x" "t" "x0"]
def st1 : Cx := fork.applyAll [.lit "t" (u 2) u64, .declare "x" "x" "t" "x1"]
def joined : Cx := join cx never "J" fork [st0, st1]
def a : ArrivalAt cx := arriveCx [("x", o 2)] [("J", 1)]
def v : SValuation := val a []

#guard covers st1 a v
#guard contentBad joined a v

end MixedJoin

/-! ## JoinBoundsHold: a bound another input holds

The conclusion asks that every fact of the join whose source is a join
holds, whatever its condition. A bound that a join inside the second input
recorded is a fact of the join under that input's literal, and need not
hold at an arrival that took the first input; the join's state covers that
arrival. -/

namespace ForeignBound

def fork : Cx := (stateAtEntry cx (sigOf [("x", u64, false)])).applyAll [.read "vx" "x" []]
def st1 : Cx := fork.addFact "K bound 0" [] (.rel (.cmp .le (n "vx") (lit 3))) .join
def joined : Cx := join cx never "J" fork [fork, st1]
def a : ArrivalAt cx := arriveCx [("x", o 10)] [("J", 0)]
def v : SValuation := val a [("entry x", u 10)]

#guard covers fork a v
#guard joined.facts.any fun f =>
  f.source == .join && f.cond == [{ join := "J", input := 1 }] &&
    !decideStated cx.toRelSetting (frameOf cx joined (evalAll cx v joined) a.entry a.store a.history) f.stated
#guard covers joined a v

end ForeignBound

/-! ## EntryCovered: a referent that holds no value

`EntryArrival` asks of a reference parameter that it holds a reference and
that its referent's root is placed where the reference names, not that the
place holds a value. Where it holds none, the referent's version has no
content, so the reference's value has none, or it has one and the
referent's root does not hold it. -/

namespace Referent

def st : Cx := stateAtEntry cx (sigOf [("p", T.ref T.pair, true)])
def a : ArrivalAt cx := arriveCx [("p", .ref (pl "obj"))] [] [("p^", "obj")]

#guard (a.store.get? (pl "obj")).isNone
#guard contentBad st a (val a [])
#guard contentBad st a (val a [("entry p^", pairV 1 2 0)])

end Referent

/-! ## CallContinuationCovered: a result outside its type's range

The statement takes the result's entry of the frame of the return with any
type and any value. The call's result enters the state with its type's
facts, so a result of 300 where the call's result type is `u8`, with the
postcondition `result == 300`, has no valuation: the postcondition fixes the
result's content and the type's range refuses it. -/

namespace ResultRange

def post : Stated := .rel (.cmp .eq (n "result") (lit 300))
def info : CallInfo cx :=
  { callee := "k",
    contract := { params := [], result := "result", requires := [], ensures := [{ route := none, body := post }] },
    values := [], result := "c", resultTy := u8, site := "call k" }
def st : Cx := {}
def a : ArrivalAt cx := arriveCx []
def after : Cx := callContinuation cx st info

#guard covers st a (val a [])
-- `PostconditionsAtReturn`, in the frame of the return.
#guard decideStated cx.toRelSetting
  (returnFrame cx [] (entryOf "result" u64 (o 300)) a.store a.store a.history) post
#guard factBad after a (val a [] [("c", o 300)])
#guard factBad after a (val a [] [("c", o 0)])

end ResultRange

/-! ## SourceFactsHold: a comparison row that states another comparison

STATE-2's branch row takes the relation a row's result states from
`rowCmp`, and `ActTaken` takes the edge from the result's value, which
`apply` gives. `StateLaws` has no law that the two agree. In the setting
where `<`'s row states `>=`, the edge that `1 < 2` takes as true adds
`1 >= 2`. -/

namespace BranchRow

def cx2 : StateSetting := cxWith fun r => if r == "<" then some .ge else none

def st : State cx2 := ({} : State cx2).applyAll
  [.lit "a" (u 1) u64, .lit "b" (u 2) u64, .row "lt" "<" ["a", "b"] T.bool]
def st' : State cx2 := st.perform (.branch "lt" true "edge")
def v : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }

def holdsAll (s : State cx2) : Bool :=
  s.facts.all fun f =>
    decideStated cx2.toRelSetting (frameOf cx2 s (evalAll cx2 v s) {} {} ([] : List Root)) f.stated

#guard holdsAll st
-- `ActTaken`: the condition's value is true.
#guard match contentIn (evalAll cx2 v st) (st.canon "lt") with
  | some (.owned w) => decide (w = Owned.bool true)
  | _ => false
#guard !holdsAll st'

end BranchRow

/-! ## HeaderCoversEveryIteration: a summary of two paths

The statement takes a header's summaries as given. A reference value takes
the first of its paths whose condition holds, so a summary of two paths
with no condition gives the root the first path's reference, where the root
holds the second's on entering the loop. -/

namespace Summary

def entering : Cx := (stateAtEntry cx (sigOf [])).applyAll
  [.lit "S" (pairV 1 0 0) T.pair, .declare "s" "s" "S" "s0", .lit "T" (pairV 2 0 0) T.pair,
   .declare "t" "t" "T" "t0", .form "rt" "t" [] (T.ref T.pair) none, .declare "r" "r" "rt" "r0"]
def h : HeaderInfo :=
  { name := "L", writes := [],
    summaries := [("r", [{ cond := [], root := "s", ver := "s0", path := [] },
                         { cond := [], root := "t", ver := "t0", path := [] }])] }
def hdr : Cx := header cx never entering h
def a : ArrivalAt cx :=
  arriveCx [("s", .owned (pairV 1 0 0)), ("t", .owned (pairV 2 0 0)), ("r", .ref (pl "t"))]
def v : SValuation := val a []

#guard covers entering a v
#guard (headerRejection never h none entering []).isNone
#guard contentBad hdr a v

end Summary

/-! ## HeaderCoversEveryIteration: a next-header input that is no step from the header

`HeaderArrival.next` takes any state of the next-header inputs that covers
the arrival, with the binder's root holding what the root of its next value
holds. Nothing says that this value is the header's binder plus one, so an
input whose next value is 0 gives a header arrival below the lower
endpoint, 5, which the binder's fact refuses. The roots' contents fix the
valuation. -/

namespace Binder

def entering : Cx := stateAtEntry cx (sigOf [("lo", u64, false), ("hi", u64, false)])
def h : HeaderInfo :=
  { name := "L", writes := [("i", [])],
    counted := some { name := "i", root := "i", value := "L i value", ver := "L i version",
                      lower := "lo", upper := "hi", next := "i next" } }
def hdr : Cx := header cx never entering h
def input : Cx :=
  entering.applyAll [.lit "z" (u 0) u64, .declare "i next" "i next" "z" "n0", .declare "i" "i" "z" "i0"]
def a0 : ArrivalAt cx := arriveCx [("lo", o 5), ("hi", o 9), ("i", o 5)]
def a1 : ArrivalAt cx :=
  { arriveCx [("lo", o 5), ("hi", o 9), ("i", o 0), ("i next", o 0)] with entry := a0.entry }
def base : List (String × Owned) := [("entry lo", u 5), ("entry hi", u 9)]

-- `HeaderArrival.base` at `a0`, then `HeaderArrival.next` at `a1`: the
-- input's state covers it, the roots of the entering state hold what they
-- held, and the binder's root holds what the root of its next value holds.
#guard covers entering a0 (val a0 base)
#guard covers hdr a0 (val a0 base [("L i value", o 5)])
#guard covers input a1 (val a1 base)
#guard (headerRejection never h none entering [input]).isNone
#guard factBad hdr a1 (val a1 base [("L i value", o 0)])
#guard !contentBad hdr a1 (val a1 base [("L i value", o 0)])

end Binder

/-! ## DerivationSound over `Models`: a frame with no root

`Models` asks of a frame only that each root it has holds its version's
content, so a frame with no root is one the state describes wherever any
frame is. In it a relation over a name has no value. `DerivationSound` for
`stateDerivation` therefore refuses every derivation that derives a
relation over a name in a state with an arrival: here the stand-in
derivation, at the exit's view of `StateProbe.ExitView`, which derives the
postcondition `result > x` as the rule asks. `LocalInvariantHolds`,
`HeaderCoversEveryIteration`, `ExitDerivedGivesReturn` and
`StepStaysCovered` take that premise, so they say nothing of a program
whose invariants or postconditions read a name. -/

namespace BareFrame

def view : St := exitView ExitView.fSig ExitView.atExit "ret"
def bare : RelFrame stSetting.toRelSetting := { ExitView.retFrame with roots := [] }

#guard (modelsProblems view bare ExitView.v).isEmpty
#guard derives (exitState ExitView.fSig ExitView.atExit "ret" ExitView.owed) ExitView.owed
#guard !decideStated stSetting.toRelSetting bare ExitView.post

end BareFrame

/-! ## StateLaws: a carried invariant a value of its type does not meet

`StateLaws.carried` asks that a carried clause holds of every value of
every type. The probes' own setting gives `Pair` the invariant
`w.lo <= w.hi`, and `Pair { lo: 5, hi: 3 }` is a value of `Pair`. The six
statements that take `StateLaws` say nothing of such a setting. -/

namespace CarriedLaw

def e : RootEntry stSetting.toRelSetting := entryOf "w" T.pair (.owned (pairV 5 3 0))

#guard (tCarried "ordered").1 == e.name
#guard tTyped (pairV 5 3 0) T.pair
#guard !decideStated stSetting.toRelSetting
  { entry := {}, now := {}, history := ([] : List Root), roots := [e] } (tCarried "ordered").2

end CarriedLaw

/-! ## A reference read after a join, and a call through it

The read of a version along a path is a part of an owned content, so the
read of a joined reference root, `vr` of `StateProbe.S2`, has no content at
the arrival the state covers. `ActTaken` asks that each value a read makes
has one, so no symbolic run reads that reference, and `ReturnArgs` asks the
same of a call's reference argument. A call through it adds its callee's
postcondition over the referent as a relation over the callee's parameter
`p`, which the caller's state has no value of: the fact has no truth value
in any frame of the state. -/

namespace JoinedReferent

def before : St := S2.joined.applyAll [.read "vr" "r" []]
def bump : CallInfo stSetting := { Bump.bumpInfo with refs := [("p", "vr")] }
def after : St := callContinuation stSetting before bump
def vAfter : SValuation :=
  witness S2.aE [("entry x", u 5), ("entry y", u 9)]
    [("call bump write 0#0", o 7), ("call bump write 0#1", o 1), ("br", o 0)]

#guard covered before S2.aE S2.vE
#guard before.has "vr" && (contentIn (evalAll stSetting S2.vE before) "vr").isNone
#guard (before.targetsOf before.nodes.length "vr").length == 2 && (before.singleTarget "vr").isNone
#guard after.facts.any fun f =>
  f.id == "call bump postcondition 0" && f.stated.names.contains "p" && !after.has "p" &&
    !decideStated stSetting.toRelSetting
      (frameOf stSetting after (evalAll stSetting vAfter after) S2.aE.entry S2.aE.store S2.aE.history) f.stated

end JoinedReferent

end StateCounter
