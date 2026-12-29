import Fixtures.States
import Whitefoot.Interface.Relations
import Whitefoot.StateProof.Header.Places
import Whitefoot.StateAcceptance

/-!
# Instances that show why part L8's statements read as they do

The sections exercise the executable conditions and conclusions of
`Whitefoot/StateStatements.lean` and the premises the corrections add
(`research/investigations/spec-redesign/LEAN-L8.md`, "Corrections before
the proofs"). A section about a corrected definition asserts what the
corrected definition gives on its instance. A section about a premise the
statement now takes pairs a `#guard` that the premise fails on its instance,
where the conclusion does not hold, with a `#guard` that it holds on the
nearest instance with the fault removed, where the conclusion does.
The comments explain the relevant premises and, where applicable, why
changing the valuation cannot restore coverage.

These decisions test concrete computations. They do not establish
`StateLaws` for a fixture setting. In particular `cx` has no row or measure
facts, and its theory step finds no contradiction and gives no supremum.
`UntakenValue` and `UnreadForm` give it a theory step of their own.
`PairParts` checks individual applications of the part typing law.

`LiteralBound`, `MeasurePlace` and `MeasureOfPart` are of another kind: each
shows a bound that STATE-4 names and the model's join first did not record,
and asserts that the corrected join records it. `PartlyReadMeasure` shows
the converse, a bound the first join recorded and STATE-4 does not.
`UnreadOperand` and `InvariantAtExit` show what two corrections take into
account: a step's transfer keeps what the step reads unchecked, and an exit
owes nothing for an invariant postcondition. The sections from `ParamType`
on are the premises no first instance showed, each built before the premise
was added. `ConstNamedNode` and `UnscopedBinder` are two premises of
`State.WellFormed` that the shared lemmas of `StateProof/Basics.lean` needed:
each shows a state and a larger one in which a fact means different things.

The sections from `ConditionalFact` on, together with `UntakenRange`,
exercise type ranges, guarded facts, and the premises on reads and frames. `UnreadName`, `IllTypedFrame` and `IllTypedReferent`
are of what the statements ask of the derivation (`DerivesSound`), and
`IllTypedEntry`, `ExitEntryType` and `ExitParameterContent` of what the
exit's view needs of the frame of the return, and `ExitViewRoot` and
`CallArgumentRoot` of the roots that view and a call's name. `ConsumedInvariant`, `ConsumedHeader`,
`ConsumedReferent`, `ConsumedBinder` and `ConsumedAtExit` are of the
premises that what a transfer reads holds a value (`ReadsHeld`, `HeldAt`,
`CallReturned`, `frameReads`). `OtherStrandWrites` is of what a step of
another source must leave as it was (`SymRun.others`, `untouchedB`).
`TruthOperand` and `BinderConstant` are of what a branch's condition and a
counted binder's edge take from the formation of the row and of the edge.
`StoreFrame` shows what `StoreChangeKeepsCovered` says of a write and of a
new binding, and `WriteGaps` what `WriteKeepsCovered` takes: the parameters
of the referents still roots, a layout whose parts lie apart, a declared
write of contents, and captured elements that lie apart; and that a range's
written version has the part and the content the store has.

A new group of instances goes in a new file under `Fixtures/`, imported by
`Fixtures.lean`, not at the end of this one.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

/-- Pair fields and Insn payload fields are u64. A vacant part has
no content for `StateLaws.parts` to type. -/
def wordParts (ps : Parts) : Bool :=
  ps.toList.all fun p => p.all fun w => tTyped w u64

/-- Check every present slot or projected element at its element type.
The backing store used by the range probes has three descriptor words
and a separate vector of slots. -/
def cxTyped (value : Owned) (ty : T) : Bool :=
  match value, ty with
  | .int b s z, .int b' s' => b == b' && s == s' && fits (.int b s) z
  | .agg _ t _, .bool => decide (t ≤ 1)
  | .agg _ t ps, .insn => decide (t ≤ 2) && wordParts ps
  | .agg _ _ ps, .pair => wordParts ps
  | w, .arr ty => w.arraySlots.any fun ps => ps.toList.all fun p => p.all fun x => cxTyped x ty
  | .agg false 0 ps, .projection ty => ps.toList.all fun p => p.all fun w => cxTyped w ty
  | .agg _ _ (.full l (.full c (.full start (.full (.agg _ _ slots) .nil)))), .wordStorage =>
    tTyped l u64 && tTyped c u64 && tTyped start u64 && wordParts slots
  | _, _ => false
termination_by structural ty

/-- The layout exercised by range formation uses the machine's
descriptor and slots. A projection has no machine type cell. -/
def arrayCells : TypeCells T where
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

/-- A fixture with a configurable comparison row and theory step. -/
def cxWith (cmp : String → Option Cmp) (contra : List Rel → Bool := fun _ => false)
    (sup : List Rel → Term → Option Int := fun _ _ => none) : StateSetting :=
  { toRelSetting := RelProbe.setting
    truth := T.bool
    rangeCells := some arrayCells
    projectionTy := projectionType
    measurePath := tMeasurePath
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
    theoryContra := contra
    theorySup := sup
    partSteps := tPartSteps
    partDepth := 1 }

/-- The setting of these instances, `<` stating its comparison. -/
def cx : StateSetting := cxWith tRowCmp

abbrev Cx := State cx

/-- A type of the setting as the probes' type, which a guard compares. -/
def asT (t : cx.Ty) : T := t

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
conclusion asks for one. `StepStaysCovered` now takes `CodeFormed`, whose
order lists every point. -/

namespace Order

/-- A code of one point, a function's entry, which its order leaves out. -/
inductive Code where
  | only

instance : SymCode Code Unit cx where
  into _ _ := .entry (sigOf [])
  order _ := []
  nextInputs _ _ := []

-- `SymRun.entry` gives a run at the point for every arrival whose entry
-- store is its store: the signature has no parameter and no requirement.
-- `HeadersAccepted` holds, the code having no header.
#guard (stateAt Code.only never ()).isNone
-- `CodeFormed` asks the order to list every point whose state is computed
-- from points it lists, the entry among them.
#guard !SymCode.orderedOn Code.only [()]

/-- The same code, whose order lists its point. -/
inductive Listed where
  | only

instance : SymCode Listed Unit cx where
  into _ _ := .entry (sigOf [])
  order _ := [()]
  nextInputs _ _ := []

#guard SymCode.orderedOn Listed.only [()]
#guard (stateAt Listed.only never ()).isSome

end Order

/-! ## SourceFactsHold: a content outside its type's range

STATE-2's type row holds of a value of its type. As first written, `Covers`
did not say that a root's content is a value of its version's type, so a
root of type `u8` whose place holds 300 was covered by its entry state, and
the read of it added the fact that it is at most 255. `Covers` now asks
that each root holds a value of its version's type, so the entry state does
not cover that arrival, by the root's type. The root's content fixes the
valuation. -/

namespace IllTypedRead

def st : Cx := stateAtEntry cx (sigOf [("b", u8, false)])
def a : ArrivalAt cx := arriveCx [("b", .owned (.int 8 false 300))]
def v : SValuation := val a [("entry b", .int 8 false 300)]

#guard (probs st a v).any (· == "the root b does not hold a value of its version's type")

end IllTypedRead

/-! ## SourceFactsHold: a version's name that is taken

`WriteKeepsCovered` took that the version a write names is new;
`SourceFactsHold` took nothing of the names an act makes. A binding whose
version's name an older version has gets that older version, whose content
is another value's. Both contents are literals, so no valuation helps.
`SourceFactsHold` now takes `Act.formedIn`, which asks the names an act
makes to be new. -/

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
#guard !(Act.declare "y" "y" "two" "V" : Act cx).formedIn st
-- With a version of a new name, the binding's root holds its value.
#guard (Act.declare "y" "y" "two" "W" : Act cx).formedIn st
#guard covers (st.perform (.declare "y" "y" "two" "W")) a' v

end TakenVersion

/-! ## WriteKeepsCovered: a written value named by a name that stands for another

A transfer reads the written value's name through `State.canon`, and
`ActTaken` first read it as written (`WriteGives`). `x`, the read of a root
whose version holds the value `five`, is a name for `five` and no node, so
`ActTaken` held of the write of `x` where the place is left holding no
value, while the state's new version holds 5. `WriteGives` now reads the
written value through `State.canon` too: the write leaves 5 at the place,
and the state after it covers the arrival. -/

namespace AliasWrite

def st : Cx := (stateAtEntry cx (sigOf [("r", u64, false)])).applyAll
  [.lit "five" (u 5) u64, .declare "s" "s" "five" "s0", .read "x" "s" []]
def a : ArrivalAt cx := arriveCx [("r", o 0), ("s", o 5)]
def v : SValuation := val a [("entry r", u 0)]
def after : Store := (a.store.put (pl "r") (contentIn (evalAll cx v st) (st.canon "x"))).getD a.store
def a' : ArrivalAt cx := { a with store := after }
def st' : Cx := st.perform (.write "r" [] (.value "x") "r1")

#guard covers st a v
#guard st.canon "x" == "five" && !st.has "x"
#guard placeUnder cx st v "r" [] == some (pl "r")
#guard (Act.write "r" [] (.value "x") "r1" : Act cx).formedIn st
-- `WriteGives`: what the write leaves is the content of the value `x` stands for.
#guard sameHeld (contentIn (evalAll cx v st) (st.canon "x")) (some (o 5))
#guard sameHeld (a'.store.get? (pl "r")) (some (o 5))
#guard covers st' a' v

end AliasWrite

/-! ## WriteKeepsCovered: two roots at one place

Nothing says that the places of two roots are apart. With `a` and `b` at one
place, a write of `a` leaves `b`'s root at its old version. The requirement
`b <= 3` is a fact of that version's value, so the valuation that keeps the
version's content fails the root, and the one that gives it the place's new
content fails the fact. `WriteKeepsCovered` now takes, in `ActTaken`, that
the place written overlaps the place of no other root (`PlaceApart`), which
the ownership and effect rules give. -/

/-- On ordinary bindings, no root of the state but `root` is placed where
it overlaps `p`. -/
def apart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) (p : Place) : Bool :=
  placeApart st a root p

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
#guard factBad st' a' v9
#guard !apart st a "a" (pl "obj")

/-- The arrival with `a` and `b` at places of their own. -/
def aApart : ArrivalAt cx := arriveCx [("a", o 1), ("b", o 1)]
def vApart : SValuation := val aApart [("entry a", u 1), ("entry b", u 1)]
def aApart' : ArrivalAt cx := { aApart with store := (aApart.store.put (pl "a") (some (o 9))).getD aApart.store }

#guard covers st aApart vApart
#guard apart st aApart "a" (pl "a")
#guard covers st' aApart' vApart

end SharedPlace

/-! ## UninhabitedBodyDerivesAll: a fact over a name that is no value yet

A fact over a name the state has no value of has no truth value in any
frame, so the state is contradictory by `Contradictory`. A step that makes a
value of that name gives the fact one: the state after it has a valuation
that makes every fact true. `UninhabitedBodyDerivesAll` now takes that the
state is well formed (`State.WellFormed`): each fact reads values of the
state. -/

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
#guard !st.WellFormed

/-- The state with the value made before the fact over it. -/
def good : Cx := (({} : Cx).applyAll [.lit "k" (u 5) u64]).addFact "claim" [] (.rel (.cmp .eq (n "k") (lit 5))) .entry

#guard good.WellFormed && holdsAll good

end DanglingName

/-! ## JoinKeepsCovered: two inputs naming two values by one name

The statement takes nothing of how the inputs relate. Two inputs that each
make a literal named `t`, 1 in one and 2 in the other, are joined with the
first input's `t`, so the arrival that took the second input, which its
state covers, finds its root holding 2 where the joined version gives 1.
`JoinKeepsCovered` now takes `joinFormed`: the inputs give one name one
node. -/

namespace MixedJoin

def fork : Cx := stateAtEntry cx (sigOf [])
def st0 : Cx := fork.applyAll [.lit "t" (u 1) u64, .declare "x" "x" "t" "x0"]
def st1 : Cx := fork.applyAll [.lit "t" (u 2) u64, .declare "x" "x" "t" "x1"]
def joined : Cx := join cx "J" fork [st0, st1]
def a : ArrivalAt cx := arriveCx [("x", o 2)] [("J", 1)]
def v : SValuation := val a []

#guard covers st1 a v
#guard contentBad joined a v
#guard !joinFormed "J" fork [st0, st1]

/-- The second input with its literal under a name of its own. -/
def st1' : Cx := fork.applyAll [.lit "t1" (u 2) u64, .declare "x" "x" "t1" "x1"]

#guard covers st1' a v
#guard joinFormed "J" fork [st0, st1']
#guard covers (join cx "J" fork [st0, st1']) a v

end MixedJoin

/-! ## JoinBoundsHold: a bound another input holds

The conclusion asks that every fact of the join whose source is a join
holds, whatever its condition. A bound that a join inside the second input
recorded is a fact of the join under that input's literal, and need not
hold at an arrival that took the first input; the join's state covers that
arrival. `JoinBoundsHold` now concludes of the bounds this join records,
its facts of the join's source that no input holds. -/

namespace ForeignBound

def fork : Cx := (stateAtEntry cx (sigOf [("x", u64, false)])).applyAll [.read "vx" "x" []]
def st1 : Cx := fork.addFact "K bound 0" [] (.rel (.cmp .le (n "vx") (lit 3))) .join
def joined : Cx := join cx "J" fork [fork, st1]
def a : ArrivalAt cx := arriveCx [("x", o 10)] [("J", 0)]
def v : SValuation := val a [("entry x", u 10)]

#guard covers fork a v
#guard joined.facts.any fun f =>
  f.source == .join && f.cond == [{ join := "J", input := 1 }] &&
    !decideStated cx.toRelSetting (frameOf cx joined (evalAll cx v joined) a.entry a.store a.history) f.stated
#guard covers joined a v
#guard joinFormed "J" fork [fork, st1]
-- Each bound the join records itself holds at the arrival.
#guard joined.facts.all fun f =>
  f.source != .join || [fork, st1].any (fun s => s.facts.any (·.id == f.id)) ||
    decideStated cx.toRelSetting (frameOf cx joined (evalAll cx v joined) a.entry a.store a.history) f.stated

end ForeignBound

/-! ## EntryCovered: a referent that holds no value

`EntryArrival` asks of a reference parameter that it holds a reference and
that its referent's root is placed where the reference names, not that the
place holds a value. Where it holds none, the referent's version has no
content, so the reference's value has none, or it has one and the
referent's root does not hold it. `EntryArrival` now asks that the
referent's place holds a value of the referent type. -/

namespace Referent

def st : Cx := stateAtEntry cx (sigOf [("p", T.ref T.pair, true)])
def a : ArrivalAt cx := arriveCx [("p", .ref (pl "obj"))] [] [("p^", "obj")]

#guard (a.store.get? (pl "obj")).isNone
#guard contentBad st a (val a [])
#guard contentBad st a (val a [("entry p^", pairV 1 2 0)])

/-- The arrival whose referent's place holds a `Pair`. -/
def aHeld : ArrivalAt cx := arriveCx [("p", .ref (pl "obj")), ("obj", .owned (pairV 1 2 0))] [] [("p^", "obj")]

#guard (aHeld.store.get? (pl "obj")).any fun h => match h with
  | .owned w => cxTyped w T.pair
  | _ => false
#guard covers st aHeld (val aHeld [("entry p^", pairV 1 2 0)])

end Referent

/-! ## CallContinuationCovered: a result outside its type's range

The statement takes the result's entry of the frame of the return with any
type and any value. The call's result enters the state with its type's
facts, so a result of 300 where the call's result type is `u8`, with the
postcondition `result == 300`, has no valuation: the postcondition fixes the
result's content and the type's range refuses it. The statement now takes
that the result's entry has the call's result type and holds a value of it
(`ResultEntry`). -/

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
-- `ResultEntry`: the entry above has the type `u64`, and 300 is no `u8`.
#guard !cxTyped (u 300) u8

/-- The same call returning 200, a `u8`, with the postcondition `result == 200`. -/
def post200 : Stated := .rel (.cmp .eq (n "result") (lit 200))
def info200 : CallInfo cx :=
  { info with contract := { info.contract with ensures := [{ route := none, body := post200 }] } }

#guard cxTyped (.int 8 false 200) u8
#guard decideStated cx.toRelSetting
  (returnFrame cx [] (entryOf "result" u8 (.owned (.int 8 false 200))) a.store a.store a.history) post200
#guard covers (callContinuation cx st info200) a (val a [] [("c", .owned (.int 8 false 200))])

end ResultRange

/-! ## SourceFactsHold: a comparison row that states another comparison

STATE-2's branch row takes the relation a row's result states from
`rowCmp`, and `ActTaken` takes the edge from the result's value, which
`apply` gives. `StateLaws` has no law that the two agree. In the setting
where `<`'s row states `>=`, the edge that `1 < 2` takes as true adds
`1 >= 2`. `StateLaws.row_cmp` now asks that a comparison row's value is the
truth of the comparison it states. -/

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

/-- Whether `<`'s value at 1 and 2 is the truth of the comparison its row
states, in a frame of the state's values: `StateLaws.row_cmp` at one
instance. -/
def rowAgrees {s : StateSetting} (st : State s) (hist : s.History) : Bool :=
  match s.rowCmp "<", s.apply "<" [u 1, u 2] with
  | some op, some z =>
    match evalRel s.toRelSetting (frameOf s st (evalAll s v st) {} {} hist) (.cmp op (n "a") (n "b")) with
    | some t => decide (z = Owned.bool t)
    | none => false
  | _, _ => false

#guard !rowAgrees st ([] : List Root)

/-- The same steps in `cx`, where `<`'s row states `<`. -/
def stCx : Cx := ({} : Cx).applyAll [.lit "a" (u 1) u64, .lit "b" (u 2) u64, .row "lt" "<" ["a", "b"] T.bool]

#guard rowAgrees stCx ([] : List Root)
#guard (stCx.perform (.branch "lt" true "edge")).facts.all fun f =>
  decideStated cx.toRelSetting
    (frameOf cx (stCx.perform (.branch "lt" true "edge")) (evalAll cx v (stCx.perform (.branch "lt" true "edge")))
      {} {} ([] : List Root)) f.stated

end BranchRow

/-! ## HeaderCoversEveryIteration: a summary of two paths

Without the arrival's capture neither candidate may be selected.
With the capture only the selected root can be read or updated. -/

def summaryHolds := summaryAgreement cx

/-- A run of the whole array `r`, as a selection there gives it. -/
def runOf (r : String) (step : RangeStep := .range) : HeaderLoc :=
  { root := r, steps := [.run step], mode := some .contiguous }

/-- An element of the array `r`. -/
def elementOf (r : String) : HeaderLoc := { root := r, steps := [.place (.index "*")] }

/-- The locations of the reference the root `x` holds, one for each root it
names. -/
def locationsOf (st : Cx) (x : String) : List HeaderLoc :=
  ((st.rootVer x).toList.flatMap st.allLocations).foldl joinLoc []

/-- Whether a next input adds nothing to the locations a header has. -/
def settledAt (h : HeaderInfo) (input : Cx) : Bool :=
  h.summaries.all fun (x, ls) => ((input.rootVer x).toList.flatMap input.allLocations).foldl joinLoc ls == ls

namespace Summary

def entering : Cx := (stateAtEntry cx (sigOf [])).applyAll
  [.lit "S" (pairV 1 0 0) T.pair, .declare "s" "s" "S" "s0", .lit "T" (pairV 2 0 0) T.pair,
   .declare "t" "t" "T" "t0", .form "rt" "t" [] (T.ref T.pair) none, .declare "r" "r" "rt" "r0"]
def h : HeaderInfo :=
  { name := "L", writes := [],
    summaries := [("r", [{ root := "s", steps := [] }, { root := "t", steps := [] }])] }
def hdr : Cx := header cx never entering h
def a : ArrivalAt cx :=
  arriveCx [("s", .owned (pairV 1 0 0)), ("t", .owned (pairV 2 0 0)), ("r", .ref (pl "t"))]
def v : SValuation := val a []

#guard covers entering a v
#guard (headerRejection never h entering []).isNone
#guard contentBad hdr a v
#guard !summaryHolds entering h v a

/-- The summary of the path `r` holds. -/
def h1 : HeaderInfo :=
  { name := "L", writes := [], summaries := [("r", [{ root := "t", steps := [] }])] }

def live : ArrivalAt cx := { a with history := [rootOf "r"] }
#guard summaryHolds entering h1 (h1.withSummaries entering live v) live
#guard h1.formedIn entering []
#guard covers (header cx never entering h1) live (h1.withSummaries entering live v)

-- One location for each root, of which the arrival enables one. Only t receives the write.
def supplied := h.withSummaries entering live v
def staged := hdr.perform (.lit "replacement" (pairV 9 0 0) T.pair)
def replace : Act cx := .through (h.summaryName "r") [] (.value "replacement") "written"
#guard h.formedIn entering [] && replace.formedIn staged
#guard summaryHolds entering h supplied live && covers hdr live supplied
#guard referenceValid hdr live supplied (h.summaryName "r") &&
  !referenceValid hdr a supplied (h.summaryName "r")
#guard
  let (st, m) := hdr.valuesFor ["r"]
  let w := supplied.supply (m.batch cx (pointFrame cx hdr supplied live))
  (m.deref "r").any fun x =>
    sameHeld (contentIn (evalAll cx w st) x) (some (.owned (pairV 2 0 0)))
#guard
  let st := staged.perform replace
  let memo := evalAll cx supplied st
  let read := fun root => (st.rootVer root).bind (contentIn memo)
  sameHeld (read "s") (some (.owned (pairV 1 0 0))) &&
    sameHeld (read "t") (some (.owned (pairV 9 0 0)))

-- The callee's write and its two observations must follow the same
-- captured root, even with values supplied for both possible effects.
def changeCall : CallInfo cx :=
  let check := fun (t : Term) z =>
    ({ route := none, body := .rel (.cmp .eq (.field t "lo") (lit z)) } : Ensures)
  { callee := "setSecond", values := [], refs := [("q", h.summaryName "r")],
    ctx := { params := [("q", T.ref T.pair)], written := ["q"] },
    contract := {
      params := ["q"], result := "out", requires := [],
      ensures := [check (.deref (.entry (.name "q"))) 2, check (.deref (.name "q")) 9] },
    result := "returned", resultTy := u64, site := "change" }
#guard changeCall.formedIn hdr
#guard
  let (st, m) := callReadMap cx hdr changeCall
  let new := Held.owned (pairV 9 0 0)
  let after := storeOf [("s", .owned (pairV 1 0 0)), ("t", new), ("r", .ref (pl "t"))]
  let frame := returnFrame cx [entryOf "q" (T.ref T.pair) (.ref (pl "t"))]
    (entryOf "out" u64 (o 0)) live.store after [rootOf "q"]
  let w := supplied.supply (m.batch cx frame ++ [("change write 0#0", some new),
    ("change write 0#1", some new), ("returned", some (o 0))])
  let memo := evalAll cx w st
  st.WellFormed && sameHeld ((st.rootVer "s").bind (contentIn memo)) (some (.owned (pairV 1 0 0))) &&
    sameHeld ((st.rootVer "t").bind (contentIn memo)) (some new) &&
    sameHeld ((m.entryDeref "q").bind (contentIn memo)) (some (.owned (pairV 2 0 0))) &&
    sameHeld ((m.deref "q").bind (contentIn memo)) (some new)

end Summary

/-! ## HeaderCoversEveryIteration: a next-header input that is no step from the header

`HeaderArrival.next` takes any state of the next-header inputs that covers
the arrival, with the binder's root holding what the root of its next value
holds. Nothing says that this value is the header's binder plus one, so an
input whose next value is 0 gives a header arrival below the lower
endpoint, 5, which the binder's fact refuses. The roots' contents fix the
valuation. `HeaderArrival.next` now asks that the binder holds the previous
header arrival's binder plus one, which was below the upper endpoint
(`NextBinder`). -/

/-- `NextBinder`, decided. -/
def nextBinder (entering : Cx) (h : HeaderInfo) (prev a : ArrivalAt cx) : Bool :=
  h.counted.all fun b =>
    match prev.place b.root with
    | some p =>
      match prev.store.get? p, a.store.get? p, (entering.names.lookup b.upper).bind prev.place with
      | some (.owned (.int bits sg z)), some (.owned (.int bits' sg' z')), some q =>
        bits == bits' && sg == sg' && z' == z + 1 &&
          (match prev.store.get? q with
           | some (.owned (.int _ _ zu)) => decide (z < zu)
           | _ => false) &&
          h.writes.all fun w => some w.1 != entering.names.lookup b.lower && some w.1 != entering.names.lookup b.upper
      | _, _, _ => false
    | none => false

namespace Binder

def entering : Cx := stateAtEntry cx (sigOf [("lo", u64, false), ("hi", u64, false)])
def h : HeaderInfo :=
  { name := "L", writes := [("i", { path := [] })],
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
#guard (headerRejection never h entering [input]).isNone
#guard factBad hdr a1 (val a1 base [("L i value", o 0)])
#guard !contentBad hdr a1 (val a1 base [("L i value", o 0)])
#guard !nextBinder entering h a0 a1

/-- The next-header input whose next value is 6, the binder's 5 plus one. -/
def input6 : Cx :=
  entering.applyAll [.lit "six" (u 6) u64, .declare "i next" "i next" "six" "n0", .declare "i" "i" "six" "i0"]
def a6 : ArrivalAt cx :=
  { arriveCx [("lo", o 5), ("hi", o 9), ("i", o 6), ("i next", o 6)] with entry := a0.entry }

#guard covers input6 a6 (val a6 base)
#guard nextBinder entering h a0 a6
#guard h.formedIn entering [input6]
#guard covers hdr a6 (val a6 base [("L i value", o 6)])

end Binder

/-! ## `Models`: a frame with no root

As first written, `Models` asked of a frame only that each root it has holds
its version's content, so a frame with no root was one the state describes
wherever any frame is, and in it a relation over a name has no value.
Part L7's `DerivationSound` for `stateDerivation` then refused every derivation that
derives a relation over a name in a state with an arrival: here the one
derivation, at the exit's view of `StateProbe.ExitView`, which derives the
postcondition `result > x` as the rule asks. `Models` now asks that the
frame's roots are the names the state reads, so the view does not describe
the bare frame, while it describes the frame of the return
(`StateProbe.ExitView`). -/

namespace BareFrame

def view : St := exitView ExitView.fSig ExitView.atExit "ret"
def bare : RelFrame stSetting.toRelSetting := { ExitView.retFrame with roots := [] }

#guard !(modelsProblems view bare ExitView.v).isEmpty
#guard derives (exitState ExitView.fSig ExitView.atExit "ret" ExitView.owed) ExitView.owed
#guard !decideStated stSetting.toRelSetting bare ExitView.post

end BareFrame

/-! ## StateLaws: a carried invariant a value of its type does not meet

`StateLaws.carried` asked that a carried clause holds of every value of
every type. The probes' own setting gives `Pair` the invariant
`w.lo <= w.hi`, and `Pair { lo: 5, hi: 3 }` is a value of `Pair`, so the six
statements that took `StateLaws` said nothing of such a setting.
`StateLaws` has no such law now; a type invariant enters a state only where
REL-3 gives it as a requirement or a postcondition, a premise of its own
(`InvariantsAtEntry`, `InvariantsAtReturn`). -/

namespace CarriedLaw

def e : RootEntry stSetting.toRelSetting := entryOf "w" T.pair (.owned (pairV 5 3 0))

#guard (tCarried "ordered").1 == e.name
#guard tTyped (pairV 5 3 0) T.pair
#guard !decideStated stSetting.toRelSetting
  { entry := {}, now := {}, history := ([] : List Root), roots := [e] } (tCarried "ordered").2

end CarriedLaw

/-! ## A reference read after a join, and a call through it

As first written, the read of a version along a path was a part of an owned
content, so the read of a joined reference root, `vr` of `StateProbe.S2`, had
no content at the arrival the state covers, and a call through it added its
callee's postcondition over the referent as a relation over the callee's
parameter `p`, which the caller's state has no value of. The read of a
version along no path is now the version's content, a reference included,
and a clause one of whose reads has no value in the state adds no fact. The
referent of a reference of two paths has a value under each path's condition
[STATE-3], so the map gives it an observation that holds the content of the
path taken (`State.hasAlternatives`), and the postcondition is a fact of that
observation after either input of the join. -/

namespace JoinedReferent

def before : St := S2.joined.applyAll [.read "vr" "r" []]
def bump : CallInfo stSetting := { Bump.bumpInfo with refs := [("p", "vr")] }
def after : St := callContinuation stSetting before bump

/-- The arrival on the edge e before the write: `s.lo` is still 1. -/
def aB : ArrivalAt stSetting :=
  arrive [("x", o 5), ("y", o 9), ("s", .owned (pairV 1 0 0)), ("t", .owned (pairV 1 0 0)), ("r", .ref (pl "s"))]
    [("J", 0)]
def vB : SValuation := witness aB [("entry x", u 5), ("entry y", u 9)]

#guard covered before aB vB
#guard before.has "vr" && (contentIn (evalAll stSetting vB before) "vr").isSome
#guard (before.targetsOf before.nodes.length "vr").length == 2 && (before.singleTarget "vr").isNone
#guard before.readsTarget "vr"
#guard !(after.facts.any fun f => f.stated.names.contains "p")
#guard after.facts.any (·.id == "call bump postcondition 0")

/-- The join and the call with pairs that keep `Pair`'s order after `bump`. -/
def ordered : St :=
  let at' := (stateAtEntry stSetting (sig [("x", u64, false), ("y", u64, false)])).applyAll
    [.lit "S" (pairV 1 8 0) T.pair, .declare "s" "s" "S" "s0", .lit "T" (pairV 1 8 0) T.pair,
      .declare "t" "t" "T" "t0", .read "vx" "x" [], .lit "ten" (u 10) u64, .row "lt" "<" ["vx", "ten"] T.bool]
  (join stSetting "J" at' [at'.applyAll S2.onActs, at'.applyAll S2.offActs]).applyAll [.read "vr" "r" []]
def orderedAfter : St := callContinuation stSetting ordered bump

/-- The arrival after the call from input `i` of the join, where the callee
left `lo` in the referent's `lo`. -/
def arrival (i : Nat) (lo : Int) : ArrivalAt stSetting :=
  arrive [("x", o (if i == 0 then 5 else 12)), ("y", o 9),
      ("s", .owned (pairV (if i == 0 then lo else 1) 8 0)), ("t", .owned (pairV (if i == 0 then 1 else lo) 8 0)),
      ("r", .ref (pl (if i == 0 then "s" else "t")))] [("J", i)]

/-- Its valuation: each pair the call leaves unknown is the referent. -/
def valuation (i : Nat) (lo : Int) : SValuation :=
  let a := arrival i lo
  { witness a [("entry x", u (if i == 0 then 5 else 12)), ("entry y", u 9)] with
    own := fun x => (orderedAfter.tyOf x).map fun ty => if stSetting.sameTy ty T.pair then .owned (pairV lo 8 0) else o 0 }

#guard bump.formedIn ordered && orderedAfter.WellFormed
#guard [0, 1].all fun i => covered orderedAfter (arrival i 7) (valuation i 7)
-- The fact speaks of the path taken: a callee that leaves 4 breaks it on each.
#guard [0, 1].all fun i => (problems orderedAfter (arrival i 4) (valuation i 4)) ==
  ["the fact call bump postcondition 0 (a call) is not true"]

end JoinedReferent

/-! ## JoinKeepsCovered: a bound over a value of a branch not taken

A join's state forms came from every fact of the state at its fork, a fact
under a condition among them, and a bound is a fact with no condition. `n`
is the read of a payload that only the first input of an earlier join `K`
makes, and `x < n` a fact under that input's literal. The later join `J`,
one of whose inputs writes `x`, recorded from that fact a bound of `x - n`,
its greatest value over the two types' ranges. At an arrival that took `K`'s
other input, `s` holds another variant, so `n` has no content and the bound
has no truth value. The roots' contents and the arrival's choices fix the
valuation. The setting is `cx` with the theory step of
`ObligationProblem/Theory.lean`, which is sound and gives its least bound. The revised
STATE-4 records a bound only below what the type ranges give the form, so
the join records none over `n` here and covers the arrival; `UntakenRange`
shows the bound it records where another input bounds the form below
that. -/

namespace UntakenValue

def cxI : StateSetting :=
  cxWith tRowCmp (ObligationProblem.contra RelProbe.setting) (ObligationProblem.sup RelProbe.setting)

abbrev CxI := State cxI

def neverI : CxI → Obligation → Bool := fun _ _ => false

def sigI : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false), ("s", T.insn, false)] : List (String × T × Bool)),
    contract := { params := ["x", "s"], result := "result", requires := [], ensures := [] }, ctx := {} }

def base : CxI := (stateAtEntry cxI sigI).applyAll [.read "vx" "x" []]
def onBranch : CxI :=
  base.applyAll [.read "n" "s" [.payload "Branch" "t"], .row "lt" "<" ["vx", "n"] T.bool, .branch "lt" true "below"]
def fork : CxI := join cxI "K" base [onBranch, base]
def wrote : CxI := fork.applyAll [.lit "seven" (u 7) u64, .write "x" [] (.value "seven") "x1"]
def joined : CxI := join cxI "J" fork [wrote, fork]

/-- An arrival that took the second input of both joins: `s` is a `Jump`. -/
def a : ArrivalAt cxI :=
  { store := storeOf [("x", o 3), ("s", .owned (jump 4))], entry := storeOf [("x", o 3), ("s", .owned (jump 4))],
    history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "K" || j == "J" then some 1 else none }
def v : SValuation :=
  { base := fun x => [("entry x", u 3), ("entry s", jump 4)].lookup x, own := fun _ => none, took := a.took,
    place := a.place }

def probsI (st : CxI) : List String := (checkCovers cxI st a v (fun _ => "")).problems

#guard (probsI fork).isEmpty
#guard joined.has "n" && (contentIn (evalAll cxI v joined) "n").isNone
#guard !(joined.facts.any fun f => f.source == .join && f.stated.names.contains "n")
#guard joined.facts.any fun f => f.source == .join
#guard (probsI joined).isEmpty

end UntakenValue

/-! ## JoinKeepsCovered: a theory step that bounds a form no frame reads

`StateLaws.theory_sound` says that a set the theory step finds contradictory
is not true in any frame. A relation that has no truth value in any frame is
true in none, so a theory step may find `F >= c + 1` contradictory for a form
`F` that no frame gives a value, and stay sound. In the setting below the
step does so for every form with a read of the field `zz`, which no type
has, for each `c` from 0 on, so 0 is its least bound of such a form, as
`TheorySup` asks. A fact of the first input that names `x` beside
such a read gives the join an arm form, each input has the supremum 0, and
the join records a bound that has no truth value at any arrival.
`StateLaws.sup_holds` now asks that a recorded supremum holds in every frame
where the relations it was computed from hold, which this step's 0 does not:
the form has no value in any frame. The arrival takes the second input,
which has no such fact. -/

namespace UnreadForm

/-- Whether a term adds, subtracts or scales a read of the field `zz`. -/
def hasOdd : Term → Bool
  | .field _ f => f == "zz"
  | .add x y => hasOdd x || hasOdd y
  | .sub x y => hasOdd x || hasOdd y
  | .mul x y => hasOdd x || hasOdd y
  | _ => false

/-- A theory step that finds `F >= k` contradictory, for `k >= 1`, where `F`
reads the field `zz`: no frame gives `F` a value, so it is sound. -/
def contraU : List Rel → Bool
  | .cmp .ge t (.lit 128 true k) :: _ => hasOdd t && decide (1 ≤ k)
  | _ => false

def supU : List Rel → Term → Option Int := fun _ F => if hasOdd F then some 0 else none

def cxU : StateSetting := cxWith tRowCmp contraU supU

abbrev CxU := State cxU

def neverU : CxU → Obligation → Bool := fun _ _ => false

def sigU : EntrySig cxU :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def odd : Term := .field (n "vx") "zz"

def fork : CxU := (stateAtEntry cxU sigU).applyAll [.read "vx" "x" []]
def first : CxU := fork.addFact "odd" [] (.rel (.cmp .le (n "vx") odd)) .branch
def joined : CxU := join cxU "J" fork [first, fork]

def a : ArrivalAt cxU :=
  { store := storeOf [("x", o 3)], entry := storeOf [("x", o 3)], history := ([] : List Root),
    place := fun r => some (pl r), took := fun j => if j == "J" then some 1 else none }
def v : SValuation :=
  { base := fun x => [("entry x", u 3)].lookup x, own := fun _ => none, took := a.took, place := a.place }

def probsU (st : CxU) : List String := (checkCovers cxU st a v (fun _ => "")).problems

-- `TheorySup` at the form the join asks of: contradictory from 0 on, not below.
#guard contraU [atLeastNext (.add (lit 0) (.mul (lit 1) odd)) 0] && !contraU [atLeastNext (.add (lit 0) (.mul (lit 1) odd)) (-1)]
-- No type of the setting has the field, so no frame reads it.
#guard [T.bool, T.pair, T.insn, u64, T.arr u64, T.ref T.pair].all fun ty => (cxU.field ty "zz").isNone
#guard (probsU fork).isEmpty
#guard joinFormed "J" fork [first, fork] && first.WellFormed
#guard !(probsU joined).isEmpty
#guard (probsU joined).all (·.startsWith "the fact J bound")
-- `StateLaws.sup_holds` fails: the supremum is given from no relation, and
-- the bound has no truth value in the frame of the join's values.
#guard supU [] (.add (lit 0) (.mul (lit 1) odd)) == some 0
#guard evalRel cxU.toRelSetting (frameOf cxU fork (evalAll cxU v fork) a.entry a.store a.history)
  (.cmp .le (.add (lit 0) (.mul (lit 1) odd)) (.lit 128 true 0)) != some true

/-- The setting with a theory step that gives no supremum of such a form,
which `sup_holds` holds of, and the same states in it. -/
def cxU0 : StateSetting := cxWith tRowCmp contraU fun _ _ => none

def sigU0 : EntrySig cxU0 :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork0 : State cxU0 := (stateAtEntry cxU0 sigU0).applyAll [.read "vx" "x" []]
def first0 : State cxU0 := fork0.addFact "odd" [] (.rel (.cmp .le (n "vx") odd)) .branch
def joined0 : State cxU0 := join cxU0 "J" fork0 [first0, fork0]

def a0 : ArrivalAt cxU0 :=
  { store := storeOf [("x", o 3)], entry := storeOf [("x", o 3)], history := ([] : List Root),
    place := fun r => some (pl r), took := fun j => if j == "J" then some 1 else none }

#guard (checkCovers cxU0 joined0 a0 v (fun _ => "")).problems.isEmpty

end UnreadForm

/-! ## UninhabitedBodyDerivesAll: contradictory inputs that name two values by one name

Each input makes a literal named `t` and holds a fact its own `t` refutes:
`t == 2` where `t` is 1, `t == 1` where `t` is 2. A literal's content is its
literal under every valuation, so both inputs are contradictory. The join
keeps the first input's `t`, under which the second input's fact is true, so
the valuation that takes the second input makes every fact of the join whose
condition holds true. The join clause now takes `joinFormed`. -/

namespace ContradictoryInputs

def in0 : Cx := (({} : Cx).applyAll [.lit "t" (u 1) u64]).addFact "f0" [] (.rel (.cmp .eq (n "t") (lit 2))) .branch
def in1 : Cx := (({} : Cx).applyAll [.lit "t" (u 2) u64]).addFact "f1" [] (.rel (.cmp .eq (n "t") (lit 1))) .branch
def joined : Cx := join cx "J" {} [in0, in1]
def v : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun j => if j == "J" then some 1 else none,
    place := fun _ => none }

def holdsAll (s : Cx) : Bool :=
  s.facts.all fun f =>
    !v.holds f.cond ||
      decideStated cx.toRelSetting (frameOf cx s (evalAll cx v s) {} {} ([] : List Root)) f.stated

#guard !holdsAll in0 && !holdsAll in1
#guard joined.joins.all fun (c, j, ins) => !v.holds c || ins.any fun i => v.took j == some i
#guard holdsAll joined
#guard !joinFormed "J" {} [in0, in1]

/-- The second input with its literal under a name of its own. -/
def in1' : Cx := (({} : Cx).applyAll [.lit "t1" (u 2) u64]).addFact "f1" [] (.rel (.cmp .eq (n "t1") (lit 1))) .branch
def joined' : Cx := join cx "J" {} [in0, in1']
def v0 : SValuation := { v with took := fun j => if j == "J" then some 0 else none }

def holdsUnder (w : SValuation) (s : Cx) : Bool :=
  s.facts.all fun f =>
    !w.holds f.cond || decideStated cx.toRelSetting (frameOf cx s (evalAll cx w s) {} {} ([] : List Root)) f.stated

#guard joinFormed "J" {} [in0, in1']
#guard !holdsUnder v0 joined' && !holdsUnder v joined'

end ContradictoryInputs

/-! ## SourceFactsHold: a constant's root that the store does not hold

A read of a constant gives the constant a root and a version with no cases.
`ActTaken` asks of the read only that the values it makes have contents,
which a valuation gives, and nothing says that the arrival's store holds the
constant at its root's place. Under a valuation that gives the version a
content the root does not hold it; under one that gives none the read has no
content, and its type's fact is not true. `ActTaken` now asks of a constant's
read that the store holds the constant at its root's place. -/

namespace ConstantRoot

def st : Cx := {}
def a : ArrivalAt cx := arriveCx []
def v : SValuation := val a [("K N", u 8)]
def st' : Cx := st.perform (.constant "x" "N")

#guard covers st a v
#guard st'.nodes.all fun n => (contentIn (evalAll cx v st') n.name).isSome
#guard contentBad st' a v
#guard factBad st' a (val a []) && !contentBad st' a (val a [])
#guard (a.store.get? (pl (State.constRootName "N"))).isNone

/-- The arrival whose store holds `N` at its root's place. -/
def aN : ArrivalAt cx := arriveCx [(State.constRootName "N", o 8)]

#guard (aN.store.get? (pl (State.constRootName "N"))).isSome
#guard covers st aN (val aN [])
#guard covers st' aN (val aN [("K N", u 8)])

-- The first read introduces a base version. A fresh assignment to
-- that version must reach the read, even if the incoming valuation
-- associated another in-range integer with the unused name.
def other := val aN [("K N", u 7)]
def again : Act cx := .constant "again" "N"
def occupied := st.addValue "K N" .own u64
def aliased := (st.addValue "other" .own u64).alias "K N" "other"
def dangling := st.setRoot (State.constRootName "N") "missing"

#guard covers st aN other && contentBad st' aN other
#guard covers st' aN (other.supply [("K N", some (o 8))])
#guard again.formedIn st && again.formedIn st' && (st'.perform again).WellFormed
#guard occupied.WellFormed && aliased.WellFormed
#guard !dangling.nodeKinds && !dangling.WellFormed
#guard !again.formedIn occupied
#guard !again.formedIn aliased
#guard !again.formedIn dangling

-- A base version may already exist in the union of two arms, even
-- if the join did not keep the root. It must have the declared type.
def retained (ty : T) := st.addNode "K N" (.ver .base) ty
def spurious := st.addNode (entryVerName (State.constRootName "N")) (.ver .base) u64

#guard again.formedIn (retained u64)
#guard !again.formedIn (retained u8)
#guard spurious.WellFormed && covers spurious aN v && contentBad (spurious.perform again) aN v
#guard !again.formedIn spurious

example : ActTaken cx st (other.supply [("K N", some (o 8))]) aN aN (.constant "x" "N") := by
  refine ⟨rfl, ?_, pl (State.constRootName "N"), u 8, u64, some 8, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro node hn _
    change node ∈ ([⟨"x", .val (.read "K N" []), u64⟩,
      ⟨"K N", .ver .base, u64⟩] : List (SNode cx)) at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    all_goals
      refine ⟨rfl, ?_⟩
      intro h he
      change some (o 8) = some h at he
      cases he
      rfl
  · intro z hz
    cases hz
    exact ⟨64, false, rfl⟩

example : ¬ ActTaken cx st other aN aN (.constant "x" "N") := by
  rintro ⟨_, _, p, w, _, _, hp, hw, hb, _⟩
  change some (pl (State.constRootName "N")) = some p at hp
  cases hp
  change some (.owned (u 8) : Held) = some (.owned w) at hw
  cases hw
  change some (u 7) = some (u 8) at hb
  exact absurd hb (by decide)

end ConstantRoot

/-! ## SourceFactsHold: a binding placed where another root is

`ActTaken` asks of a binding's coming to exist that its value is put at its
root's new place, and nothing says that this place is apart from the places
of the other roots. A binding placed where `x` is leaves `x`'s root at its
old version, and the requirement `x <= 3` is a fact of that version's value,
so each valuation fails the root or the fact. `ActTaken` now asks that the
binding's place overlaps the place of no other root. -/

namespace DeclaredOver

def st : Cx := (stateAtEntry cx (sigOf [("x", u64, false)] [.rel (.cmp .le (n "x") (lit 3))])).applyAll
  [.lit "nine" (u 9) u64]
def a : ArrivalAt cx := arriveCx [("x", o 1)]
def v : SValuation := val a [("entry x", u 1)]
def after : Store := (a.store.put (pl "x") (contentIn (evalAll cx v st) (st.canon "nine"))).getD a.store
def a' : ArrivalAt cx := { arriveCx [("x", o 1)] [] [("y", "x")] with store := after }
def st' : Cx := st.perform (.declare "y" "y" "nine" "y0")
def v1 : SValuation := val a' [("entry x", u 1)]
def v9 : SValuation := val a' [("entry x", u 9)]

#guard covers st a v
#guard (a.store.put (pl "x") (contentIn (evalAll cx v st) (st.canon "nine"))).isSome
#guard !st.has "y0"
#guard contentBad st' a' v1 && !factBad st' a' v1
#guard factBad st' a' v9
#guard !apart st a "y" (pl "x")

/-- The binding placed at a place of its own. -/
def aOwn : ArrivalAt cx := { a with store := (a.store.put (pl "y") (some (o 9))).getD a.store }

#guard apart st a "y" (pl "y")
#guard covers st' aOwn v

end DeclaredOver

/-! ## SourceFactsHold: a branch on a value whose type is not the truth type

A value that is the result of no comparison, truth or query row states, as a
branch condition, that it holds the variant `True`. `ActTaken` asks that its
content is the machine's truth value, and nothing says that its type is the
truth type: a value of the enum `Insn` whose content is the machine's `true`
is a value of its type, holding the variant numbered 1, and the atom that it
holds `True` has no truth value, `Insn` having no such variant. `ActTaken`
now asks that the condition's type is the truth type. -/

namespace BranchOnOther

def st : Cx := ({} : Cx).applyAll [.lit "c" (Owned.bool true) T.insn]
def st' : Cx := st.perform (.branch "c" true "edge")
def v : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }

def holdsAll (s : Cx) : Bool :=
  s.facts.all fun f =>
    decideStated cx.toRelSetting (frameOf cx s (evalAll cx v s) {} {} ([] : List Root)) f.stated

#guard cxTyped (Owned.bool true) T.insn
#guard holdsAll st
#guard match contentIn (evalAll cx v st) (st.canon "c") with
  | some (.owned w) => decide (w = Owned.bool true)
  | _ => false
#guard !holdsAll st'
#guard (st.tyOf (st.canon "c")).map asT != some (asT cx.truth)

/-- The condition a value of the truth type. -/
def stBool : Cx := ({} : Cx).applyAll [.lit "c" (Owned.bool true) T.bool]

#guard (stBool.tyOf (stBool.canon "c")).map asT == some (asT cx.truth)
#guard holdsAll (stBool.perform (.branch "c" true "edge"))

end BranchOnOther

/-! ## HeaderCoversEveryIteration: a next-header arrival that took another input of an outer join

`HeaderArrival.next` asks that the later arrival keeps the places and the
unwritten contents of the earlier one, not the inputs that the joins before
the loop took. The header's state holds each fact of a join before the loop
under that join's literal, so an arrival that differs from the entering one
only in the input the join `J` took is asked the other input's fact. The
next-header input here is the empty state, which covers every arrival.
`HeaderArrival.next` now asks that the arrival keeps the input each join the
entering state names took (`TookKept`). -/

/-- The joins a state names (`State.namesJoin`). -/
def namedJoins (st : Cx) : List String :=
  let ofCond := fun (c : Cond) => c.map (·.join)
  st.joins.flatMap (fun e => e.2.1 :: ofCond e.1) ++ st.facts.flatMap (fun f => ofCond f.cond) ++
    st.nodes.flatMap fun n => match n.kind with
      | .ver (.joined j _) => [j]
      | .ver (.cond c _ _ _) => ofCond c
      | .val (.refRead reads selection) =>
        selection.joins.map (·.2.choice) ++ reads.flatMap fun r => ofCond r.target.cond
      | .val (.guarded ts _) | .val (.summary ts) | .val (.ref ts) => ts.flatMap fun t => ofCond t.cond
      | .val (.handed call) => call.targets.flatMap fun t => ofCond t.target.cond
      | .ver (.stored _ call _ t) => (t :: call.targets).flatMap fun t => ofCond t.target.cond
      | _ => []

/-- `TookKept`, decided. -/
def tookKept (st : Cx) (prev a : ArrivalAt cx) : Bool :=
  (namedJoins st).all fun j => st.namesJoin j && a.took j == prev.took j

namespace OuterChoice

def fork : Cx := (stateAtEntry cx (sigOf [("x", u64, false)])).applyAll [.read "vx" "x" []]
def low : Cx := fork.addFact "low" [] (.rel (.cmp .lt (n "vx") (lit 5))) .branch
def high : Cx := fork.addFact "high" [] (.rel (.cmp .ge (n "vx") (lit 5))) .branch
def entering : Cx := join cx "J" fork [low, high]
def h : HeaderInfo := { name := "L", writes := [] }
def hdr : Cx := header cx never entering h
def a0 : ArrivalAt cx := arriveCx [("x", o 3)] [("J", 0)]
def a1 : ArrivalAt cx := arriveCx [("x", o 3)] [("J", 1)]
def v0 : SValuation := val a0 [("entry x", u 3)]
def v1 : SValuation := val a1 [("entry x", u 3)]

-- `HeaderArrival.base` at `a0`, then `HeaderArrival.next` at `a1`.
#guard covers entering a0 v0
#guard covers hdr a0 v0
#guard covers ({} : Cx) a1 v1
#guard (headerRejection never h entering [({} : Cx)]).isNone
#guard factBad hdr a1 v1 && !contentBad hdr a1 v1
#guard !tookKept entering a0 a1

/-- The next-header arrival that keeps the input `J` took. -/
def a1' : ArrivalAt cx := arriveCx [("x", o 3)] [("J", 0)]

#guard tookKept entering a0 a1'
#guard covers hdr a1' v0

end OuterChoice

/-! ## ExitDerivedGivesReturn: a route with no variant number

`owedAtExit` owes a routed postcondition only where `variantOf` gives its
route a variant number, and the statement asks of `variantOf` only that the
numbers it gives are right. Where it gives a route none, the exit owes
nothing for the route's postcondition, and the conclusion still asks that it
holds where the returned value holds the route's variant. The statement now
takes that `variantOf` numbers every route of the contract, and an exit then
owes the postcondition. -/

namespace RouteNumber

def rt : Route := { result := none, variant := "Branch", binds := [] }
def post : Stated := .rel (.cmp .eq (lit 0) (lit 1))
def contract : Contract :=
  { params := [], result := "result", requires := [], ensures := [{ route := some rt, body := post }] }
def st : Cx := ({} : Cx).applyAll [.lit "ret" (branch 4 6) T.insn]
def a : ArrivalAt cx := arriveCx []
def v : SValuation := val a []
def result : RootEntry cx.toRelSetting := entryOf "result" T.insn (.owned (branch 4 6))
def frame : RelFrame cx.toRelSetting := returnFrame cx [] result a.entry a.store a.history

#guard (owedAtExit contract { mayHold := none } false (fun _ => none)).isEmpty
#guard covers st a v
#guard sameHeld (contentIn (evalAll cx v st) (st.canon "ret")) (some result.held)
#guard evalRel cx.toRelSetting frame (.isV (n "result") false "Branch") == some true
#guard !decideStated cx.toRelSetting frame ((({ route := some rt, body := post } : Ensures).atResult "result").1)
#guard !(contract.ensures.all fun e => e.route.all fun r => ((fun _ => none : Route → Option Nat) r).isSome)
#guard contract.ensures.all fun e => e.route.all fun r => (RelProbe.branchNumber r).isSome
#guard !(owedAtExit contract { mayHold := none } false RelProbe.branchNumber).isEmpty

end RouteNumber

/-! ## CallContinuationCovered: a routed postcondition where the result holds another variant

A route guards the entire fact. The other variant has no payload field
for the postcondition, but its actual value still covers the arrival. -/

namespace RoutedElsewhere

def rt : Route := { result := none, variant := "Branch", binds := [{ field := "t", bound := "bt" }] }
def info : CallInfo cx :=
  { callee := "k",
    contract := { params := [], result := "result", requires := [],
                  ensures := [{ route := some rt, body := .rel (.cmp .le (n "bt") (lit 5)) }] },
    values := [], result := "c", resultTy := T.insn, site := "call k" }
def a : ArrivalAt cx := arriveCx []
def after : Cx := callContinuation cx {} info
def frame : RelFrame cx.toRelSetting :=
  returnFrame cx [] (entryOf "result" T.insn (.owned (jump 4))) a.store a.store a.history

-- `PostconditionsAtReturn`: the returned value does not hold the route's variant.
#guard evalRel cx.toRelSetting frame (.isV (n "result") false "Branch") == some false
-- The valuation that gives the result the value the call returned covers the arrival.
#guard covers after a (val a [] [("c", .owned (jump 4))])
#guard covers after a (val a [] [("c", .owned (branch 4 6))])

end RoutedElsewhere

/-! ## STATE-4 against the model: a literal an input passes

STATE-4 puts the input's value in place of the joined value, and a literal's
value is the constant it is (`State.termOf`, which every fact reads a value
by). The model puts the input's value in a form by its name, so the theory
step is given only the range of the literal's type. Two inputs write 7 and 3
to `x`: the rule's bound of the joined value is 7, the model records the
greatest value of `u64`, and the one derivation, which reads the bound,
does not derive `x <= 7` after the join. -/

namespace LiteralBound

open UntakenValue (cxI CxI neverI)

def sigL : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def base : CxI := (stateAtEntry cxI sigL).applyAll [.read "vx" "x" []]
def seven : CxI := base.applyAll [.lit "seven" (u 7) u64, .write "x" [] (.value "seven") "x1"]
def three : CxI := base.applyAll [.lit "three" (u 3) u64, .write "x" [] (.value "three") "x2"]
def joined : CxI := join cxI "J" base [seven, three]

/-- The constant of the bound a join records of the form that is the one
value `x`. -/
def boundOf (st : CxI) (x : String) : Option Int :=
  st.facts.findSome? fun f =>
    match f.source, f.stated with
    | .join, .rel (.cmp .le (.add (.lit _ _ k) (.name y)) (.lit _ _ c)) =>
      if k == 0 && y == x then some c else none
    | _, _ => none

#guard joined.rootVer "x" == some "J x" && joined.has "J x value"
#guard boundOf joined "J x value" == some 7
#guard ObligationProblem.derives (σ := cxI) joined (.holds .localInvariant 0 (.rel (.cmp .le (n "x") (lit 7))) none)

end LiteralBound

/-! ## STATE-4 against the model: a measure of a binding that is no integer

STATE-4 bounds each measure that some input reads of a value whose inputs
pass different values of that measure. The model looks for the measures an
input reads only under a binding whose value is an integer or a truth
value, and no integer or truth value has a measure
(`RelSetting.IntsHaveNoParts`), so it forms no such place. Two inputs write
arrays of two and of three elements to `xs`, each reads its `len` and holds
that it is at most the number written: the join gave `xs` a joined version,
made no value for the joined `len` and recorded no bound. The corrected join
makes the joined `len` and records that it is at most 3. -/

namespace MeasurePlace

open UntakenValue (cxI CxI neverI)

def sigM : EntrySig cxI :=
  { fn := "f", params := ([("xs", T.arr u64, false)] : List (String × T × Bool)),
    contract := { params := ["xs"], result := "result", requires := [], ensures := [] }, ctx := {} }

def base : CxI := stateAtEntry cxI sigM
def two : CxI :=
  ((base.applyAll [.lit "A" (arrV [1, 2]) (T.arr u64), .write "xs" [] (.value "A") "xs1"]).measureOf
    "lenA" "A" "len").addFact "two" [] (.rel (.cmp .le (n "lenA") (lit 2))) .branch
def three : CxI :=
  ((base.applyAll [.lit "B" (arrV [1, 2, 3]) (T.arr u64), .write "xs" [] (.value "B") "xs2"]).measureOf
    "lenB" "B" "len").addFact "three" [] (.rel (.cmp .le (n "lenB") (lit 3))) .branch
def joined : CxI := join cxI "J" base [two, three]

/-- The names of a state's measure values. -/
def measures (st : CxI) : List String :=
  st.nodes.filterMap fun n =>
    match n.kind with
    | .val (.measure _ _) => some n.name
    | _ => none

#guard joined.rootVer "xs" == some "J xs"
#guard (measures two).contains "lenA" && (measures three).contains "lenB"
#guard (measures joined).contains "J xs value.len"
#guard joined.facts.any fun f => f.source == .join && f.stated.names.contains "J xs value.len"

end MeasurePlace

/-! ## STATE-4 against the model: a measure of a part of a joined value

The value whose measure STATE-4 bounds need not be a binding's whole value.
Two inputs write arrays of two and of three elements to `rows[0]` and each
reads `rows[0].len`: the measure is read of a read of the root's version
along a path, which the join did not look at, whatever the binding's type,
so it made no value for the joined `rows[0].len` and recorded no bound. The
corrected join makes it and records that it is at most 3. -/

namespace MeasureOfPart

open UntakenValue (cxI CxI neverI)
open MeasurePlace (measures)

def sigP : EntrySig cxI :=
  { fn := "f", params := ([("rows", T.arr (T.arr u64), false)] : List (String × T × Bool)),
    contract := { params := ["rows"], result := "result", requires := [], ensures := [] }, ctx := {} }

def base : CxI := (stateAtEntry cxI sigP).applyAll [.lit "zero" (u 0) u64]
def two : CxI :=
  ((base.applyAll [.lit "A" (arrV [1, 2]) (T.arr u64), .write "rows" [.index "zero"] (.value "A") "rows1",
    .read "rowA" "rows" [.index "zero"]]).measureOf "lenA" "rowA" "len").addFact
    "two" [] (.rel (.cmp .le (n "lenA") (lit 2))) .branch
def three : CxI :=
  ((base.applyAll [.lit "B" (arrV [1, 2, 3]) (T.arr u64), .write "rows" [.index "zero"] (.value "B") "rows2",
    .read "rowB" "rows" [.index "zero"]]).measureOf "lenB" "rowB" "len").addFact
    "three" [] (.rel (.cmp .le (n "lenB") (lit 3))) .branch
def joined : CxI := join cxI "J" base [two, three]

#guard joined.rootVer "rows" == some "J rows"
#guard two.has "rowA" && three.has "rowB"
#guard (measures two).contains "lenA" && (measures three).contains "lenB"
#guard (measures joined).contains "J rows[zero] value.len"
#guard joined.facts.any fun f => f.source == .join && f.stated.names.contains "J rows[zero] value.len"

end MeasureOfPart

/-! ## STATE-4 against the model: a measure that only one input reads

A measure that some input reads of a value whose inputs pass different
values of it is a bounded place of STATE-4, whether or not the other inputs
read it, and a state form has the joined value in place of `x0` for every
bounded place. The fork reads `xs.len` as `len0` and holds `i + len0 <= 10`.
The first input writes `xs` and reads no `len`; the second writes `xs`, reads
its `len` and writes `i`. The rule's one state form of that fact is over the
joined `i` and the joined `len`; the first input holds no fact of its `len`,
so it has no supremum of the form, and the rule records no bound from the
fact. The model forms no place for the measure, so its state form keeps
`len0`, each input has a supremum, and the join records `i + len0 <= 10`
over the joined `i` and the length `xs` had at the fork. A join that forms a
measure place only where every remaining input reads the measure records
the same bound. The corrected join forms the place, makes no joined value
for it, and takes no state form from a fact that names `len0`. -/

namespace PartlyReadMeasure

open UntakenValue (cxI CxI neverI)
open MeasurePlace (measures)

def sigQ : EntrySig cxI :=
  { fn := "f", params := ([("xs", T.arr u64, false), ("i", u64, false)] : List (String × T × Bool)),
    contract := { params := ["xs", "i"], result := "result", requires := [], ensures := [] }, ctx := {} }

def atFork : CxI :=
  ((stateAtEntry cxI sigQ).applyAll [.read "vi" "i" [], .read "vxs" "xs" []]).measureOf "len0" "vxs" "len"
def base : CxI :=
  ((atFork.addFact "low" [] (.rel (.cmp .le (n "vi") (lit 4))) .branch).addFact
    "cap" [] (.rel (.cmp .le (n "len0") (lit 6))) .branch).addFact
    "room" [] (.rel (.cmp .le (.add (n "vi") (n "len0")) (lit 10))) .branch
def shrink : CxI :=
  base.applyAll [.lit "A" (arrV [1, 2]) (T.arr u64), .write "xs" [] (.value "A") "xs1"]
def reset : CxI :=
  (((base.applyAll [.lit "B" (arrV [1, 2, 3]) (T.arr u64), .write "xs" [] (.value "B") "xs2"]).measureOf
    "lenB" "B" "len").applyAll [.own "z" u64, .write "i" [] (.value "z") "i1"]).addFact
    "small" [] (.rel (.cmp .le (n "z") (lit 2))) .branch
def joined : CxI := join cxI "J" base [shrink, reset]

-- The second input reads the measure of the array it wrote, the first none.
#guard (measures reset).contains "lenB" && (measures shrink).all (· == "len0")
#guard joined.rootVer "xs" == some "J xs" && joined.rootVer "i" == some "J i" && joined.has "J i value"
-- No value is made for the joined measure, no bound names the length at the
-- fork, and the join still bounds the joined `i` alone.
#guard (measures joined).all fun m => m == "len0" || m == "lenB"
#guard !(joined.facts.any fun f => f.source == .join && f.stated.names.contains "len0")
#guard joined.facts.any fun f => f.source == .join && f.stated.names == ["J i value"]

/-- The first input with the `len` of the array it wrote read too: every
input reads the measure, so it is a place with a joined value. -/
def shrinkRead : CxI := shrink.measureOf "lenA" "A" "len"
def joinedRead : CxI := join cxI "J" base [shrinkRead, reset]

#guard (measures joinedRead).contains "J xs value.len"
#guard joinedRead.facts.any fun f =>
  f.source == .join && f.stated.names.contains "J xs value.len" && f.stated.names.contains "J i value"

end PartlyReadMeasure

/-! ## UninhabitedBodyDerivesAll: a join of no inputs

The statement's join clause takes that every input is contradictory, which
holds of no inputs, and concludes that the join is. The join of no inputs is
the state at the fork, and a fork that covers an arrival is not
contradictory. STATE-4's join is a point that two or more edges reach.
`joinFormed` now asks for an input. -/

namespace EmptyJoin

def st : Cx := (stateAtEntry cx (sigOf [("x", u64, false)])).applyAll [.read "vx" "x" []]
def joined : Cx := join cx "J" st []
def a : ArrivalAt cx := arriveCx [("x", o 3)]
def v : SValuation := val a [("entry x", u 3)]

#guard joined.nodes.length == st.nodes.length && joined.facts.length == st.facts.length &&
  joined.joins.length == st.joins.length && joined.roots.length == st.roots.length
-- The valuation chooses among no joins and makes every fact true.
#guard joined.joins.isEmpty
#guard covers joined a v
#guard !joinFormed "J" st []
#guard joinFormed "J" st [st]

end EmptyJoin

/-! ## A step's transfer keeps what the step reads unchecked

A branch on a name the state has no value of adds a fact over that name, and
a row applied to such names adds a value that reads them: the transfer makes
nothing of a name in use, and still leaves a state whose fact and whose
value read no value of the state. So a statement that a step's transfer
keeps a state well formed has to take that the step reads values of the
state, beside the freshness of what it makes: `Act.formedIn` asks it. -/

namespace UnreadOperand

def branched : Cx := ({} : Cx).applyAll [.branch "k" true "s"]
def applied : Cx := ({} : Cx).applyAll [.row "r" "<" ["p", "q"] T.bool]

#guard !branched.has "k" && branched.facts.any fun f => f.stated.names.contains "k"
#guard applied.has "r" && !applied.has "p" && !applied.has "q"
#guard !branched.WellFormed && !applied.WellFormed
#guard !({} : Cx).actsFormed [.branch "k" true "s"]
#guard !({} : Cx).actsFormed [.row "r" "<" ["p", "q"] T.bool]
-- With the values made first, the acts are formed and keep the state well formed.
def made : List (Act cx) := [.lit "k" (Owned.bool true) T.bool, .lit "p" (u 1) u64, .lit "q" (u 2) u64]
#guard ({} : Cx).actsFormed (made ++ [.branch "k" true "s", .row "r" "<" ["p", "q"] T.bool])
#guard (({} : Cx).applyAll (made ++ [.branch "k" true "s", .row "r" "<" ["p", "q"] T.bool])).WellFormed

end UnreadOperand

/-! ## What an exit owes of an invariant postcondition

REL-3's type invariant row gives a result whose type carries an invariant
that invariant as a postcondition, after the written ones. The obligations
of an exit and of a call are the written postconditions' and the written
requirements' alone: a contract with none owes nothing, for a result of the
type `Pair`, whose `ordered` `CarriedLaw` shows false of a value of the
type. So a statement that derives the postconditions at a return from an
exit's obligations concludes of the written ones only. -/

namespace InvariantAtExit

def c : Contract := { params := [], result := "result", requires := [], ensures := [] }
def ctx : PlaceCtx RelProbe.setting := { results := [("result", .pair)] }

#guard (owedAtExit c { mayHold := none } false (fun _ => none)).isEmpty
#guard (owedAtCall c []).isEmpty
#guard (invariantPositions RelProbe.setting ctx).any fun p => p.1 == "result" && p.2.2 == .postcondition

end InvariantAtExit

/-! ## CallContinuationCovered: a parameter's entry of another type than its argument

The meaning of a variant atom reads the type of the name's entry, so a
return frame whose parameter entry has another type than the argument can
make a postcondition true that the caller's fact over the argument, read at
the argument's type, makes false. The argument holds `Branch { t: 4, c: 6 }`
of `Insn`, the variant numbered 1, which is also a value of `Bool` holding
`True`; the postcondition `p is True` holds in the frame whose entry of `p`
has the type `Bool`, and the continuation's fact `x is True` has no truth
value, `Insn` having no variant `True`. `ReturnArgs` asks each entry to have
its argument's type, and in the frame that does the postcondition does not
hold. -/

namespace ParamType

def post : Stated := .rel (.isV (n "p") false "True")
def info : CallInfo cx :=
  { callee := "k",
    contract := { params := ["p"], result := "result", requires := [], ensures := [{ route := none, body := post }] },
    ctx := { params := [("p", T.insn)] }, values := [("p", "x")], result := "c", resultTy := u64, site := "call k" }
def st : Cx := ({} : Cx).applyAll [.lit "x" (branch 4 6) T.insn]
def a : ArrivalAt cx := arriveCx []
def after : Cx := callContinuation cx st info

def retWith (ty : T) : RelFrame cx.toRelSetting :=
  returnFrame cx [entryOf "p" ty (.owned (branch 4 6))] (entryOf "result" u64 (o 0)) a.store a.store a.history

#guard info.argumentsFormed st && st.WellFormed
#guard !info.formedIn st
#guard
  let valid := { info with contract := { info.contract with
    ensures := [{ route := none, body := .rel (.isV (n "p") false "Branch") }] } }
  valid.formedIn st
#guard cxTyped (branch 4 6) T.bool
#guard decideStated cx.toRelSetting (retWith T.bool) post
#guard covers st a (val a [])
#guard factBad after a (val a [] [("c", o 0)])
-- `ReturnArgs`: the argument's type is `Insn`, and with it the postcondition
-- does not hold at the return.
#guard (st.tyOf (st.canon "x")).map asT == some T.insn
#guard !decideStated cx.toRelSetting (retWith T.insn) post

end ParamType

/-! ## HeaderCoversEveryIteration: an invariant that a next-header input reads at another root

A loop's invariant `x <= 5` is derived on each next-header input in that
input's state, where the name `x` reads whatever root it reads there. An
input that sets `x` to 9 and then binds the name `x` anew to a root holding
3 derives the invariant, and the header's fact that its `x` is at most 5 is
false at the arrival from that input. `HeaderInfo.formedIn` asks that the
invariants read, in each next-header input, the roots they read on entering
the loop. -/

namespace InvariantRoots

open UntakenValue (cxI CxI)

def derivesI : CxI → Obligation → Bool := ObligationProblem.derives (σ := cxI)

def sigX : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [.rel (.cmp .le (n "x") (lit 5))], ensures := [] },
    ctx := {} }

def entering : CxI := stateAtEntry cxI sigX
def h : HeaderInfo :=
  { name := "L", writes := [("x", { path := [] })], invariants := [.rel "small" (.cmp .le (n "x") (lit 5))] }
def hdr : CxI := header cxI derivesI entering h
def input : CxI :=
  entering.applyAll [.lit "nine" (u 9) u64, .write "x" [] (.value "nine") "x1", .lit "three" (u 3) u64,
    .declare "x" "w" "three" "w0"]

def a0 : ArrivalAt cxI :=
  { store := storeOf [("x", o 4)], entry := storeOf [("x", o 4)], history := ([] : List Root),
    place := fun r => some (pl r), took := fun _ => none }
def a1 : ArrivalAt cxI := { a0 with store := storeOf [("x", o 9), ("w", o 3)] }
def vI (a : ArrivalAt cxI) (own : List (String × Held)) : SValuation :=
  { base := fun x => [("entry x", u 4)].lookup x, own := fun x => own.lookup x, took := a.took, place := a.place }
def probsAt (st : CxI) (a : ArrivalAt cxI) (v : SValuation) : List String := (checkCovers cxI st a v (fun _ => "")).problems

#guard (headerRejection derivesI h entering [input]).isNone
#guard (probsAt entering a0 (vI a0 [])).isEmpty
#guard (probsAt hdr a0 (vI a0 [("L x", o 4)])).isEmpty
#guard (probsAt input a1 (vI a1 [])).isEmpty
-- The root `x` holds 9 at the arrival from the input, which fixes the
-- header version's content, and the header's invariant fact is false.
#guard (probsAt hdr a1 (vI a1 [("L x", o 9)])).any (·.startsWith "the fact")
#guard !h.formedIn entering [input]

/-- The input that sets `x` to 3 and binds no name anew. -/
def input3 : CxI := entering.applyAll [.lit "three" (u 3) u64, .write "x" [] (.value "three") "x1"]
def a3 : ArrivalAt cxI := { a0 with store := storeOf [("x", o 3)] }

#guard h.formedIn entering [input3]
#guard (headerRejection derivesI h entering [input3]).isNone
#guard (probsAt hdr a3 (vI a3 [("L x", o 3)])).isEmpty

end InvariantRoots

/-! ## A node of the name `valuesFor` gives a read

`valuesFor` names the read of a version along a path by them, and makes it
only where no node has the name. A literal of that name, made before the
read, is what the map maps the parameter to: the parameter's root holds 3
and the map reads 9, so a requirement or an invariant read through the map
would be a fact of 9 (`ValuesForCovered`, `TransfersExtend`). `Act.formedIn`
asks the names an act makes to be of no form a transfer names what it makes
by, and `State.WellFormed` asks a node of that form to be that read. -/

namespace TransferName

def st0 : Cx := stateAtEntry cx (sigOf [("x", u64, false)])
/-- The name `valuesFor` gives the read of the parameter's version. -/
def y : String := ((st0.valuesFor ["x"]).2.name "x").getD ""
def st : Cx := st0.applyAll [.lit y (u 9) u64]
def a : ArrivalAt cx := arriveCx [("x", o 3)]
def v : SValuation := val a [("entry x", u 3)]

#guard y != "" && !st0.has y
#guard covers st a v
#guard (st.valuesFor ["x"]).2.name "x" == some y
#guard sameHeld (contentIn (evalAll cx v (st.valuesFor ["x"]).1) y) (some (o 9))
#guard !(Act.lit y (u 9) u64 : Act cx).formedIn st0
#guard !st.WellFormed

/-- The literal under a name of no such form. -/
def stGood : Cx := st0.applyAll [.lit "nine" (u 9) u64]

#guard (Act.lit "nine" (u 9) u64 : Act cx).formedIn st0 && stGood.WellFormed
#guard sameHeld (contentIn (evalAll cx v (stGood.valuesFor ["x"]).1) y) (some (o 3))

end TransferName

/-! ## SourceFactsHold: a binding that declares a root the state has

A binding's coming to exist gives its root a new place. Where the root is a
parameter's, whose version at entry the state keeps, the activation's entry
store holds nothing at the new place, while the version at entry holds 1,
and the requirement `x <= 5` is a fact of that version's value, so each
valuation fails the entry clause or the fact. `Act.formedIn` asks that a
binding declares no root the state has. -/

namespace RootRedeclared

def st : Cx := (stateAtEntry cx (sigOf [("x", u64, false)] [.rel (.cmp .le (n "x") (lit 5))])).applyAll
  [.lit "nine" (u 9) u64]
def a : ArrivalAt cx := arriveCx [("x", o 1)]
def v : SValuation := val a [("entry x", u 1)]
def a' : ArrivalAt cx :=
  { a with store := (a.store.put (pl "x2") (some (o 9))).getD a.store,
           place := fun r => if r == "x" then some (pl "x2") else a.place r }
def st' : Cx := st.perform (.declare "y" "x" "nine" "y0")

#guard covers st a v
#guard (probs st' a' v).any (·.startsWith "the root x did not hold")
#guard (probs st' a' (val a' [])).any (·.startsWith "the fact")
#guard !(Act.declare "y" "x" "nine" "y0" : Act cx).formedIn st

/-- The binding of a root of its own. -/
def aY : ArrivalAt cx := { a with store := (a.store.put (pl "y") (some (o 9))).getD a.store }

#guard (Act.declare "y" "y" "nine" "y0" : Act cx).formedIn st
#guard covers (st.perform (.declare "y" "y" "nine" "y0")) aY v

end RootRedeclared

/-! ## JoinKeepsCovered: inputs that give one root versions of two types

The joined version takes the type of the first input's version. Where the
second input binds `x` to a `Pair`, the arrival that took it holds a `Pair`
at `x`'s place, which is no value of the joined version's type `u64`.
`joinFormed` asks the inputs to give each root they share versions of one
type. -/

namespace JoinType

def fork : Cx := stateAtEntry cx (sigOf [])
def in0 : Cx := fork.applyAll [.lit "one" (u 1) u64, .declare "x" "x" "one" "x0"]
def in1 : Cx := fork.applyAll [.lit "P" (pairV 1 2 0) T.pair, .declare "x" "x" "P" "x1"]
def a : ArrivalAt cx := arriveCx [("x", .owned (pairV 1 2 0))] [("J", 1)]
def v : SValuation := val a []

#guard covers in1 a v
#guard (probs (join cx "J" fork [in0, in1]) a v).any (·.startsWith "the root x does not hold a value")
#guard !joinFormed "J" fork [in0, in1]

def in1' : Cx := fork.applyAll [.lit "two" (u 2) u64, .declare "x" "x" "two" "x1"]
def a' : ArrivalAt cx := arriveCx [("x", o 2)] [("J", 1)]

#guard joinFormed "J" fork [in0, in1']
#guard covers in1' a' (val a' []) && covers (join cx "J" fork [in0, in1']) a' (val a' [])

end JoinType

/-! ## StepStaysCovered: an input that names the join

A join reads the input an arrival took by the join's name, the most recent
choice. Where an input is itself a join of that name, the arrival that took
its second input and then the outer join's first has its inner choice
overwritten: the inner joined version, which the outer join keeps for `x`,
reads the inner first input's 5 where the root holds 7. `joinFormed` asks
that no input names the join. -/

namespace JoinNamesItself

def fork : Cx := stateAtEntry cx (sigOf [])
def p0 : Cx := fork.applyAll [.lit "five" (u 5) u64, .declare "x" "x" "five" "x0"]
def p1 : Cx := fork.applyAll [.lit "seven" (u 7) u64, .declare "x" "x" "seven" "x1"]
def p2 : Cx := fork.applyAll [.lit "nine" (u 9) u64, .declare "x" "x" "nine" "x2"]

def joinsOf (inner : String) : Cx := join cx "J" fork [join cx inner fork [p0, p1], p2]

/-- The arrival after the inner join, which took its second input, and the
same arrival after the outer join's first input. -/
def aInner (inner : String) : ArrivalAt cx := arriveCx [("x", o 7)] [(inner, 1)]
def aOuter (inner : String) : ArrivalAt cx :=
  arriveCx [("x", o 7)] (if inner == "J" then [("J", 0)] else [("J", 0), (inner, 1)])

#guard covers (join cx "J" fork [p0, p1]) (aInner "J") (val (aInner "J") [])
#guard contentBad (joinsOf "J") (aOuter "J") (val (aOuter "J") [])
#guard !joinFormed "J" fork [join cx "J" fork [p0, p1], p2]

#guard covers (join cx "K" fork [p0, p1]) (aInner "K") (val (aInner "K") [])
#guard joinFormed "J" fork [join cx "K" fork [p0, p1], p2]
#guard covers (joinsOf "K") (aOuter "K") (val (aOuter "K") [])

end JoinNamesItself

/-! ## JoinKeepsCovered: an input with a node of a name the join gives

A join names a root's joined version by the join and the root, and makes it
only where no node has the name. An input with a literal of that name gives
the joined root that literal, 1, where the arrival that took the input holds
5. `joinFormed` asks that no input has a node whose name begins with the
join's. -/

namespace JoinNameTaken

def fork : Cx := stateAtEntry cx (sigOf [])
def in0 : Cx := fork.applyAll [.lit "J x" (u 1) u64, .lit "five" (u 5) u64, .declare "x" "x" "five" "x0"]
def in1 : Cx := fork.applyAll [.lit "seven" (u 7) u64, .declare "x" "x" "seven" "x1"]
def a : ArrivalAt cx := arriveCx [("x", o 5)] [("J", 0)]
def v : SValuation := val a []

#guard covers in0 a v
#guard contentBad (join cx "J" fork [in0, in1]) a v
#guard !joinFormed "J" fork [in0, in1]

def in0' : Cx := fork.applyAll [.lit "k" (u 1) u64, .lit "five" (u 5) u64, .declare "x" "x" "five" "x0"]

#guard joinFormed "J" fork [in0', in1]
#guard covers (join cx "J" fork [in0', in1]) a v

end JoinNameTaken

/-! ## CallContinuationCovered: a result named by a node of the state

A call's continuation makes its result's value only where no node has its
name. A result named by a literal of the state, 1, is that literal, and the
postcondition `result == 5` is a fact of it, false under every valuation.
`CallInfo.formedIn` asks the result's name to be new. -/

namespace ResultTaken

def post : Stated := .rel (.cmp .eq (n "result") (lit 5))
def infoOf (result : String) : CallInfo cx :=
  { callee := "k",
    contract := { params := [], result := "result", requires := [], ensures := [{ route := none, body := post }] },
    values := [], result, resultTy := u64, site := "call k" }
def st : Cx := ({} : Cx).applyAll [.lit "c" (u 1) u64]
def a : ArrivalAt cx := arriveCx []

#guard covers st a (val a [])
#guard factBad (callContinuation cx st (infoOf "c")) a (val a [] [("c", o 5)])
#guard !(infoOf "c").formedIn st

#guard (infoOf "c2").formedIn st
#guard covers (callContinuation cx st (infoOf "c2")) a (val a [] [("c2", o 5)])

end ResultTaken

/-! ## HeaderCoversEveryIteration: an entering state with a node of a name the header gives

A header names a written root's header version by the header and the root,
and makes it only where no node has the name. An entering state with a
literal of that name gives the root the literal, 1, where the arrival on
entering the loop holds 3. `HeaderInfo.formedIn` asks that no node of the
entering state has a name that begins with the header's. -/

namespace HeaderNameTaken

def h : HeaderInfo := { name := "L", writes := [("x", { path := [] })] }
def enteringWith (lit : String) : Cx :=
  (stateAtEntry cx (sigOf [("x", u64, false)])).applyAll [.lit lit (u 1) u64]
def a : ArrivalAt cx := arriveCx [("x", o 3)]
def v : SValuation := val a [("entry x", u 3)] [("L x", o 3)]

#guard covers (enteringWith "L x") a v
#guard contentBad (header cx never (enteringWith "L x") h) a v
#guard !h.formedIn (enteringWith "L x") []

#guard h.formedIn (enteringWith "k") []
#guard covers (header cx never (enteringWith "k") h) a v

end HeaderNameTaken

/-! ## HeaderCoversEveryIteration: a next-header input that gives a root another type

A header version has the type of the root's version on entering the loop. A
next-header input whose root `x` has a `Pair` gives the header arrival a
`Pair` at `x`'s place, which is no value of the header version's type `u64`.
`HeaderInfo.formedIn` asks each next-header input to give each root of the
entering state a version of the type it has there. -/

namespace HeaderType

def h : HeaderInfo := { name := "L", writes := [("x", { path := [] })] }
def entering : Cx := stateAtEntry cx (sigOf [("x", u64, false)])
def hdr : Cx := header cx never entering h
/-- The input keeps the original entry version. Only its current version
has the wrong type for this header. An ordinary write preserves the type,
so construct the version a malformed input would supply directly. -/
def input : Cx :=
  let st := entering.perform (.lit "P" (pairV 1 2 0) T.pair)
  (st.addNode "x1" (.ver (.value "P")) T.pair).setRoot "x" "x1"
def a0 : ArrivalAt cx := arriveCx [("x", o 3)]
def a1 : ArrivalAt cx := { arriveCx [("x", .owned (pairV 1 2 0))] with entry := a0.entry }

#guard covers entering a0 (val a0 [("entry x", u 3)])
#guard input.WellFormed
#guard covers input a1 (val a1 [("entry x", u 3)])
#guard (probs hdr a1 (val a1 [("entry x", u 3)] [("L x", .owned (pairV 1 2 0))])).any
  (·.startsWith "the root x does not hold a value")
#guard !h.formedIn entering [input]

def input4 : Cx := entering.applyAll [.lit "four" (u 4) u64, .write "x" [] (.value "four") "x1"]
def a4 : ArrivalAt cx := { arriveCx [("x", o 4)] with entry := a0.entry }

#guard h.formedIn entering [input4]
#guard covers input4 a4 (val a4 [("entry x", u 3)])
#guard covers hdr a4 (val a4 [("entry x", u 3)] [("L x", o 4)])

end HeaderType

/-! ## HeaderCoversEveryIteration: a slot vacated and refilled across two iterations

The loop writes only `xs[i].hi`. Its first iteration leaves slot 1 vacant and
its second refills it with a pair whose `lo` is 7, where it was 4 on entering
the loop. The header version reads `xs[1].lo` at its entering value in every
iteration [STATE-5], so no own value gives the third arrival's content.
`UnwrittenKept` refuses the first step: `headerOverlay` takes `hi` alone from
the later content, and a slot that holds no value there leaves the slot as it
was. It took a slot's presence from the later content before, so both steps
passed the comparison with the content just before, and `UnwrittenKept` also
asks every earlier content to agree with the later arrival's where it agrees
with the arrival's before. The entering version's content is fixed by
`KeepsInputs`. -/

namespace VacatedSlot

def pats : List ChangedPlace := [{ path := [.index "i", .field "hi"] }]
def h : HeaderInfo := { name := "L", writes := [("xs", { path := [.index "i", .field "hi"] })] }
def arr (ps : List (Option Owned)) : Owned := .arrayParts 2 (Parts.ofList ps)
def o0 : Owned := arr [some (pairV 1 2 3), some (pairV 4 5 6)]
def o1 : Owned := arr [some (pairV 1 8 3), none]
def o2 : Owned := arr [some (pairV 1 9 3), some (pairV 7 9 7)]
def ty : T := T.arr T.pair

#guard [o0, o1, o2].all (cxTyped · ty)
-- Neither step passes `UnwrittenKept`'s comparison of an ordinary root: a loop
-- that writes `hi` alone neither vacates a slot nor fills one.
#guard headerOverlay cx false o0 o1 ty pats == arr [some (pairV 1 8 3), some (pairV 4 5 6)]
#guard headerOverlay cx false o1 o2 ty pats == arr [some (pairV 1 9 3), none]
#guard headerOverlay cx false o0 o2 ty pats == arr [some (pairV 1 9 3), some (pairV 4 9 6)]

def entering : Cx := stateAtEntry cx (sigOf [("xs", ty, false)])
def hdr : Cx := header cx never entering h
def a0 : ArrivalAt cx := arriveCx [("xs", .owned o0)]
def at_ (w : Owned) : ArrivalAt cx := { arriveCx [("xs", .owned w)] with entry := a0.entry }
def input (w : Owned) : Cx := entering.applyAll [.lit "next" w ty, .write "xs" [] (.value "next") "xs1"]
def v (w : Owned) : SValuation := val (at_ w) [("entry xs", o0)] [("L xs", .owned w)]

#guard h.formedIn entering [input o1, input o2]
#guard covers entering a0 (val a0 [("entry xs", o0)])
#guard covers (input o1) (at_ o1) (val (at_ o1) [("entry xs", o0)])
#guard covers (input o2) (at_ o2) (val (at_ o2) [("entry xs", o0)])
-- The header covers neither arrival after the first.
#guard contentBad hdr (at_ o1) (v o1)
#guard contentBad hdr (at_ o2) (v o2)
#guard contentBad hdr (at_ o2) (v (arr [some (pairV 1 9 3), none]))

/-! An honest iteration, which keeps both slots and writes only their `hi`,
passes the premise for every earlier content (`honestRound`), and neither step
above does. -/

theorem roots_eq : entering.roots = [("xs", entryVerName "xs")] := by decide +kernel
theorem formal_none : entering.formal? "xs" = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)
theorem ty_eqT : (entering.tyOf (entryVerName "xs")).map asT = some ty := by decide +kernel
theorem ty_eq : entering.tyOf (entryVerName "xs") = some ty := by
  have hb := ty_eqT
  revert hb
  cases entering.tyOf (entryVerName "xs") with
  | none => intro hb; simp at hb
  | some y =>
    intro hb
    have hy : asT y = ty := Option.some.inj hb
    exact congrArg some hy
theorem projection_none : (entering.projectionOf "xs").isSome = false := by decide +kernel
theorem pats_eq : (h.writes.filter (·.1 == "xs")).map (·.2) = pats := by decide +kernel

def p1 : Owned := arr [some (pairV 1 8 3), some (pairV 4 8 6)]
def p2 : Owned := arr [some (pairV 1 9 3), some (pairV 4 9 6)]

theorem stored_o0 : (at_ o0).store.get? (pl "xs") = some (.owned o0) := by decide +kernel
theorem stored_o1 : (at_ o1).store.get? (pl "xs") = some (.owned o1) := by decide +kernel
theorem stored_o2 : (at_ o2).store.get? (pl "xs") = some (.owned o2) := by decide +kernel
theorem stored_p1 : (at_ p1).store.get? (pl "xs") = some (.owned p1) := by decide +kernel
theorem stored_p2 : (at_ p2).store.get? (pl "xs") = some (.owned p2) := by decide +kernel

theorem mem_roots : ("xs", entryVerName "xs") ∈ entering.roots := by
  rw [roots_eq]
  exact List.mem_singleton.mpr rfl

example : ¬ UnwrittenKept cx entering h (at_ o0) (at_ o1) := by
  intro hk
  unfold UnwrittenKept at hk
  have hr := hk.2.2.2 ("xs", entryVerName "xs") mem_roots (pl "xs") rfl
  simp only [formal_none, stored_o0, stored_o1, ty_eq, projection_none, pats_eq] at hr
  exact (by decide +kernel : headerOverlay cx false o0 o1 ty pats ≠ o1) hr.1

example : ¬ UnwrittenKept cx entering h (at_ o1) (at_ o2) := by
  intro hk
  unfold UnwrittenKept at hk
  have hr := hk.2.2.2 ("xs", entryVerName "xs") mem_roots (pl "xs") rfl
  simp only [formal_none, stored_o1, stored_o2, ty_eq, projection_none, pats_eq] at hr
  exact (by decide +kernel : headerOverlay cx false o1 o2 ty pats ≠ o2) hr.1

theorem field_hiT : (cx.field T.pair "hi").map (fun p => (p.1, asT p.2)) = some (1, u64) := by
  decide +kernel
theorem field_hi : cx.field T.pair "hi" = some (1, u64) := by
  have hb := field_hiT
  revert hb
  cases cx.field T.pair "hi" with
  | none => intro hb; simp at hb
  | some p =>
    intro hb
    have hy : (p.1, asT p.2) = (1, u64) := Option.some.inj hb
    exact congrArg some hy

/-- The path to `hi` in slot `k`. -/
def hiAt (k : Nat) : Path := [Layout.slots, k, 1]

/-- The numbers of the slots a content has. -/
def slotNumbers (o : Owned) : List Nat := ((o.at? [Layout.slots]).map Owned.partNumbers).getD []

/-- The parts that `hi` below a subscript names, in any setting whose arrays
hold their elements in one slot sequence. -/
theorem hi_parts {σ : StateSetting} {arrTy el fieldTy : σ.Ty} (o : Owned) (hsl : σ.slotsPath arrTy = [Layout.slots])
    (hel : σ.element arrTy = some el) (hf : σ.field el "hi" = some (1, fieldTy)) :
    ChangedPlace.partsIn σ false o arrTy { path := [.index "i", .field "hi"] } = (slotNumbers o).map hiAt := by
  show ChangedPlace.partsFrom σ false o arrTy { path := [.index "i", .field "hi"] } = _
  rw [StateProof.HeaderPlaces.partsFrom_path (c := { path := [.index "i", .field "hi"] }) rfl
    fun x hx => SStep.noConfusion (Option.some.inj hx)]
  have field : ∀ w : Option Owned, wildParts σ false w el [.field "hi"] = [([1], fieldTy)] := by
    intro w
    simp only [wildParts, hf, List.map_cons, List.map_nil]
  have below : slotsBelow σ false arrTy = [Layout.slots] := hsl
  have held : ((some o).bind fun a => a.at? (slotsBelow σ false arrTy)) = o.at? [Layout.slots] := by
    rw [below]
    exact Option.bind_some ..
  show List.map Prod.fst (wildParts σ false (some o) arrTy [.index "i", .field "hi"]) = _
  unfold slotNumbers
  rw [wildParts, hel, held]
  cases o.at? [Layout.slots] with
  | none => rfl
  | some c =>
    show List.map Prod.fst (c.partNumbers.flatMap fun k => (wildParts σ false (c.at? [k]) el [.field "hi"]).map
      fun x => (slotsBelow σ false arrTy ++ k :: x.1, x.2)) = List.map hiAt c.partNumbers
    have named : (fun k => (wildParts σ false (c.at? [k]) el [.field "hi"]).map
        fun x => (slotsBelow σ false arrTy ++ k :: x.1, x.2)) = fun k => [(hiAt k, fieldTy)] := by
      funext k
      rw [field, below]
      first | done | rfl
    rw [named]
    generalize c.partNumbers = L
    induction L with
    | nil => rfl
    | cons k L ih =>
      rw [List.flatMap_cons, List.map_append, ih]
      rfl

/-- The overlay takes `hi` in each slot of the content it starts from. -/
theorem over_eq (o w : Owned) :
    headerOverlay cx false o w ty pats = ((slotNumbers o).map hiAt).foldl (takeFrom w) o :=
  congrArg (List.foldl (takeFrom w) o) (hi_parts (σ := cx) o rfl rfl field_hi)

/-- What is above every `hi` keeps its shape. -/
theorem fold_shape (w : Owned) (x : Path) (hx : x.length < 3) : ∀ (L : List Nat) (o : Owned),
    shapeAt (some ((L.map hiAt).foldl (takeFrom w) o)) x = shapeAt (some o) x
  | [], _ => rfl
  | k :: L, o => by
    rw [List.map_cons, List.foldl_cons, fold_shape w x hx L]
    exact StateProof.HeaderPlaces.take_shape fun hp => by
      have hl := hp.length_le
      simp only [hiAt, List.length_cons, List.length_nil] at hl
      omega

/-- A part with the shape of a pair is one that can hold a new `hi`. -/
theorem hi_settable {o : Owned} {k : Nat} (h : shapeAt (some o) [Layout.slots, k] = some (some (false, 0, 3)))
    (y : Option Owned) : (o.setAt (hiAt k) y).isSome = true := by
  rw [StateProof.CallWrites.shapeAt_some] at h
  obtain ⟨c, hc, hs⟩ := Option.map_eq_some_iff.1 h
  refine (StateProof.setAt_isSome [Layout.slots, k] o 1 y).2 ⟨c, hc, StateProof.setAt_lt ?_ y⟩
  cases c
  case agg hp t ps =>
    simp only [Owned.shape, Option.some.injEq, Prod.mk.injEq] at hs
    show 1 < ps.length
    omega
  all_goals cases hs

/-- Above `hi` the later content holds aggregates. -/
theorem above_hi (x : Path) (k : Nat) (hk : k = 0 ∨ k = 1) (hx : x <+: hiAt k) (hne : ¬ hiAt k <+: x) :
    (shapeAt (some p2) x).join.isSome = true := by
  have hl : x.length < 3 := by
    refine Nat.lt_of_le_of_ne hx.length_le fun he => hne ?_
    rw [hx.eq_of_length he]
    exact List.prefix_refl _
  have ht := List.prefix_iff_eq_take.1 hx
  generalize x.length = n at hl ht
  clear hx hne
  subst ht
  rcases hk with rfl | rfl <;> rcases n with _ | _ | _ | n <;> first | decide +kernel | omega

open StateProof.HeaderPlaces in
theorem keeps (o0 : Owned) (h0 : headerOverlay cx false o0 p1 ty pats = p1) :
    headerOverlay cx false o0 p2 ty pats = p2 := by
  rw [over_eq] at h0 ⊢
  -- The parts taken are the `hi` of slots 0 and 1.
  have shape : ∀ x : Path, x.length < 3 → shapeAt (some o0) x = shapeAt (some p1) x := fun x hx => by
    rw [← fold_shape p1 x hx (slotNumbers o0) o0, h0]
  have hn : slotNumbers o0 = [0, 1] := by
    have h := shape [Layout.slots] (by decide)
    rw [show shapeAt (some p1) [Layout.slots] = some (some (false, 0, 2)) by decide +kernel,
      StateProof.CallWrites.shapeAt_some] at h
    obtain ⟨c, hc, hs⟩ := Option.map_eq_some_iff.1 h
    unfold slotNumbers
    rw [hc]
    cases c
    case agg hp t ps =>
      simp only [Owned.shape, Option.some.injEq, Prod.mk.injEq] at hs
      exact congrArg List.range hs.2.2
    all_goals cases hs
  rw [hn] at h0 ⊢
  change takeFrom p1 (takeFrom p1 o0 (hiAt 0)) (hiAt 1) = p1 at h0
  change takeFrom p2 (takeFrom p2 o0 (hiAt 0)) (hiAt 1) = p2
  have hs0 := hi_settable ((shape [Layout.slots, 0] (by decide)).trans (by decide +kernel)) (p2.at? (hiAt 0))
  have hs1 := hi_settable ((shape [Layout.slots, 1] (by decide)).trans (by decide +kernel)) (p2.at? (hiAt 1))
  have hp : takeFrom p2 (takeFrom p2 p1 (hiAt 0)) (hiAt 1) = p2 := by decide +kernel
  have clear : ∀ k, (k = 0 ∨ k = 1) → o0.unmapped (hiAt k) = true := fun k hk =>
    StateProof.unmapped_iff.2 fun x r e hr m hm => by
      have hl := congrArg List.length e
      have hr := List.length_pos_iff.2 hr
      simp only [hiAt, List.length_cons, List.length_nil, List.length_append] at hl
      have short : ∀ j, ¬ hiAt j <+: x := fun j hj => by
        have := hj.length_le
        simp only [hiAt, List.length_cons, List.length_nil] at this
        omega
      have above := above_hi x k hk ⟨r, e.symm⟩ (short k)
      have later : shapeAt (some p2) x = shapeAt (some p1) x := by
        rw [← hp, take_shape (short 1), take_shape (short 0)]
      rw [later, ← shape x (by omega), StateProof.CallWrites.shapeAt_some, hm] at above
      cases above
  have first : (takeFrom p2 o0 (hiAt 0)).at? (hiAt 0) = p2.at? (hiAt 0) :=
    take_taken (by decide +kernel) (clear 0 (.inl rfl)) hs0
  have zero := take_own (q := hiAt 1) first
  have one : (takeFrom p2 (takeFrom p2 o0 (hiAt 0)) (hiAt 1)).at? (hiAt 1) = p2.at? (hiAt 1) := by
    rcases take_part (q := hiAt 0) ⟨hs1, clear 1 (.inr rfl)⟩ with hs | hs
    · exact take_taken (by decide +kernel) hs.2 hs.1
    · exact take_own hs
  refine StateProof.CallWrites.value_ext _ _ p2 (Nat.le_refl _) fun x => ?_
  by_cases a0 : hiAt 0 <+: x
  · exact .inl (at_below zero a0)
  by_cases a1 : hiAt 1 <+: x
  · exact .inl (at_below one a1)
  have hshape : shapeAt (some (takeFrom p2 (takeFrom p2 o0 (hiAt 0)) (hiAt 1))) x = shapeAt (some p2) x := by
    have h1 : shapeAt (some p1) x = shapeAt (some o0) x := by rw [← h0, take_shape a1, take_shape a0]
    have h2 : shapeAt (some p2) x = shapeAt (some p1) x := by rw [← hp, take_shape a1, take_shape a0]
    rw [take_shape a1, take_shape a0, h2, h1]
  by_cases b0 : x <+: hiAt 0
  · refine .inr ⟨hshape, ?_⟩
    rw [hshape]
    exact above_hi x 0 (.inl rfl) b0 a0
  by_cases b1 : x <+: hiAt 1
  · refine .inr ⟨hshape, ?_⟩
    rw [hshape]
    exact above_hi x 1 (.inr rfl) b1 a1
  left
  have h1 : p1.at? x = o0.at? x := by rw [← h0, take_beside a1 b1, take_beside a0 b0]
  have h2 : p2.at? x = p1.at? x := by rw [← hp, take_beside a1 b1, take_beside a0 b0]
  rw [take_beside a1 b1, take_beside a0 b0, h2, h1]

/-- An honest iteration passes the corrected premise. -/
theorem honestRound : UnwrittenKept cx entering h (at_ p1) (at_ p2) := by
  unfold UnwrittenKept
  refine ⟨fun _ _ => rfl, rfl, fun x _ _ _ => rfl, ?_⟩
  intro r hr p hp
  rw [roots_eq, List.mem_singleton] at hr
  subst hr
  obtain rfl : p = pl "xs" := Option.some.inj (hp.symm.trans rfl)
  simp only [formal_none, stored_p1, stored_p2, ty_eq, projection_none, pats_eq]
  exact ⟨by decide +kernel, keeps⟩

end VacatedSlot

/-! ## HeaderCoversEveryIteration: a root emptied and refilled across two iterations

The loop writes only `x.hi`. `UnwrittenKept` lets a written root's content
change from or to no value at all, comparing nothing, wherever the header
lists the root as written, whatever the place written. So the first
iteration may consume `x` and the second may give it a pair whose `lo` is 7,
where it was 1 on entering the loop: each step passes, while the header
version reads `x.lo` at its entering value in every iteration [STATE-5]. The
header covers neither arrival: whatever its own value, it holds the entering
content with at most `hi` changed. A program empties a root only by a write of
the whole root, which the header does not list. The corrected premise lets a
root's content change from or to no value only where the loop replaces its
binding, so it refuses the first step, and a loop that writes the whole root
passes it (`wholeStep`). -/

namespace VacatedRoot

def h : HeaderInfo := { name := "L", writes := [("x", { path := [.field "hi"] })] }
def ty : T := T.pair
def o0 : Owned := pairV 1 2 3
def o2 : Owned := pairV 7 9 7
def entering : Cx := stateAtEntry cx (sigOf [("x", ty, false)])
def hdr : Cx := header cx never entering h
def a0 : ArrivalAt cx := arriveCx [("x", .owned o0)]
def a1 : ArrivalAt cx := { arriveCx [] with entry := a0.entry }
def a2 : ArrivalAt cx := { arriveCx [("x", .owned o2)] with entry := a0.entry }
def gone : Cx := entering.applyAll [.write "x" [] .consumed "x1"]
def back : Cx := entering.applyAll [.lit "next" o2 ty, .write "x" [] (.value "next") "x1"]

#guard h.formedIn entering [gone, back]
#guard covers entering a0 (val a0 [("entry x", o0)])
#guard covers gone a1 (val a1 [("entry x", o0)])
#guard covers back a2 (val a2 [("entry x", o0)])
-- The header covers neither arrival, whose `x` is empty and then another pair.
#guard contentBad hdr a1 (val a1 [("entry x", o0)])
#guard contentBad hdr a2 (val a2 [("entry x", o0)] [("L x", .owned o2)])
#guard contentBad hdr a2 (val a2 [("entry x", o0)])
#guard headerOverlay cx false o0 o2 ty [{ path := [.field "hi"] }] != o2

theorem roots_eq : entering.roots = [("x", entryVerName "x")] := by decide +kernel
theorem formal_none : entering.formal? "x" = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)
theorem ty_eqT : (entering.tyOf (entryVerName "x")).map asT = some ty := by decide +kernel
theorem ty_eq : entering.tyOf (entryVerName "x") = some ty := by
  have hb := ty_eqT
  revert hb
  cases entering.tyOf (entryVerName "x") with
  | none => intro hb; simp at hb
  | some y =>
    intro hb
    have hy : asT y = ty := Option.some.inj hb
    exact congrArg some hy
theorem stored0 : a0.store.get? (pl "x") = some (.owned o0) := by decide +kernel
theorem stored1 : a1.store.get? (pl "x") = none := by decide +kernel
theorem stored2 : a2.store.get? (pl "x") = some (.owned o2) := by decide +kernel
theorem kept_not : h.replacesBinding "x" = false := by decide +kernel

theorem mem_roots : ("x", entryVerName "x") ∈ entering.roots := by
  rw [roots_eq]
  exact List.mem_singleton.mpr rfl

/-- The corrected premise refuses the first step: a write of `x.hi` does not
empty `x`. -/
example : ¬ UnwrittenKept cx entering h a0 a1 := by
  intro hk
  unfold UnwrittenKept at hk
  have hr := hk.2.2.2 ("x", entryVerName "x") mem_roots (pl "x") rfl
  simp only [formal_none, stored0, stored1, ty_eq, kept_not] at hr
  revert hr
  decide +kernel

/-- A loop that writes the whole root may empty it. -/
def hWhole : HeaderInfo := { name := "L", writes := [("x", { path := [] })] }

theorem wholeStep : UnwrittenKept cx entering hWhole a0 a1 := by
  unfold UnwrittenKept
  refine ⟨fun _ _ => rfl, rfl, fun x _ _ _ => rfl, ?_⟩
  intro r hr p hp
  rw [roots_eq, List.mem_singleton] at hr
  subst hr
  obtain rfl : p = pl "x" := Option.some.inj (hp.symm.trans rfl)
  simp only [formal_none, stored0, stored1, ty_eq]
  first
    | exact Or.inr (by decide +kernel)
    | decide +kernel

end VacatedRoot

/-! ## HeaderCoversEveryIteration: a root that holds a reference and is written below

`typedHeld` held of a reference at every type with neither a range nor
variants, so a state could cover an arrival at which a root of a struct type
holds a reference. The loop writes `x.hi`. The entering state covered the
arrival on entering the loop. A header version's content was an overlay of
owned values only, so it was no content or an owned one whatever own value
the valuation gave it, while the store holds the reference. A reference is now a
content of reference types alone, so neither state covers the arrival. A struct
there is covered. -/

namespace StoredReference

def entering : Cx := (stateAtEntry cx (sigOf [])).applyAll [.own "z" T.pair, .declare "x" "x" "z" "x0"]
def h : HeaderInfo := { name := "L", writes := [("x", { path := [.field "hi"] })] }
def hdr : Cx := header cx never entering h
def held : Held := .ref (pl "y")
def a : ArrivalAt cx := arriveCx [("x", held), ("y", .owned (pairV 1 2 3))]
def v (own : Option Held) : SValuation :=
  val a [] (("z", held) :: own.toList.map fun w => ("L x", w))

#guard entering.WellFormed && h.formedIn entering [entering]
#guard !typedHeld cx held T.pair
#guard !covers entering a (v none)
#guard [some held, none, some (.owned (pairV 1 2 3))].all fun own => !covers hdr a (v own)

/-- The arrival with a struct at `x`. -/
def aPair : ArrivalAt cx := arriveCx [("x", .owned (pairV 4 5 6)), ("y", .owned (pairV 1 2 3))]
#guard covers entering aPair (val aPair [] [("z", .owned (pairV 4 5 6))])

end StoredReference

/-! ## HeaderCoversEveryIteration: a join a fact's condition names and the state does not record

`TookKept` kept the input of each join the entering state records. A fact's
condition may name a join it does not record: the fact asks nothing of an
arrival that took another input or none, and a later arrival that took the
named input is asked it. `TookKept` now keeps the input of each join the
state names, so it refuses that arrival. -/

namespace UnrecordedChoice

def entering : Cx := ({} : Cx).addFact "never" [⟨"K", 0⟩] (.rel falsumRel) .branch
def h : HeaderInfo := { name := "L", writes := [] }
def hdr : Cx := header cx never entering h
def a0 : ArrivalAt cx := arriveCx []
def a1 : ArrivalAt cx := arriveCx [] [("K", 0)]

#guard entering.WellFormed && h.formedIn entering [({} : Cx)] && entering.namesJoin "K"
#guard covers entering a0 (val a0 []) && covers ({} : Cx) a1 (val a1 [])
#guard factBad hdr a1 (val a1 [])
#guard !tookKept entering a0 a1

/-- A later arrival that took no input of `K`, as the first did, is covered. -/
def a2 : ArrivalAt cx := arriveCx []
#guard tookKept entering a0 a2 && covers hdr a2 (val a2 [])

example : ¬ TookKept entering a0 a1 := fun hk => by
  have h1 := hk "K" (by decide +kernel)
  revert h1
  decide +kernel

end UnrecordedChoice

/-! ## HeaderCoversEveryIteration: a counted loop's endpoints that are no integers of one type

`HeaderInfo.formedIn` asked of a counted loop's endpoints only that they are
names in scope. Endpoints that hold pairs make the binder's fact a
comparison with no truth value. A lower endpoint of a narrower type than the
upper one gives the binder that narrower type, which a later value of the
binder leaves. `HeaderInfo.formedIn` now asks that both endpoints' roots
have one integer type and that the binder's next value has it in each
next-header input. The next-header inputs below each give `i next` a value,
so that one clause alone refuses each instance. -/

namespace EndpointTypes

def h : HeaderInfo := Binder.h
def pairs : Cx := stateAtEntry cx (sigOf [("lo", T.pair, false), ("hi", T.pair, false)])
def p : Owned := pairV 1 2 3
def aP : ArrivalAt cx := arriveCx [("lo", .owned p), ("hi", .owned p), ("i", .owned p)]
def vP : SValuation := val aP [("entry lo", p), ("entry hi", p)] [("L i value", .owned p)]

/-- A next-header input whose `i next` holds `w` of type `ty`. -/
def nextOf (st : Cx) (w : Owned) (ty : T) : Cx :=
  st.applyAll [.lit "z" w ty, .declare "i next" "i next" "z" "n0"]

#guard pairs.WellFormed
#guard covers pairs aP vP
#guard factBad (header cx never pairs h) aP vP
-- The next value has the endpoints' one type, which is no integer type.
#guard (nextOf pairs p T.pair).WellFormed && !h.formedIn pairs [nextOf pairs p T.pair]

def b (z : Int) : Owned := .int 8 false z
def mixed : Cx := stateAtEntry cx (sigOf [("lo", u8, false), ("hi", u64, false)])
def at_ (z : Int) : ArrivalAt cx :=
  { arriveCx [("lo", .owned (b 255)), ("hi", o 300), ("i", .owned (b z)), ("i next", .owned (b z))] with
    entry := storeOf [("lo", .owned (b 255)), ("hi", o 300)] }
def vM (z : Int) : SValuation :=
  val (at_ z) [("entry lo", b 255), ("entry hi", u 300)] [("L i value", .owned (b z))]

#guard mixed.WellFormed
#guard covers mixed (at_ 255) (vM 255) && covers (header cx never mixed h) (at_ 255) (vM 255)
#guard covers mixed (at_ 256) (vM 256) && nextBinder mixed h (at_ 255) (at_ 256)
#guard contentBad (header cx never mixed h) (at_ 256) (vM 256)
-- The next value has the lower endpoint's integer type, and the upper has another.
#guard (nextOf mixed (b 255) u8).WellFormed && !h.formedIn mixed [nextOf mixed (b 255) u8]

/-! With `u64` endpoints the next value alone can be refused: at another
type, and at a formal's referent, whose place agrees with its version only
at the paths its function's row names. -/

#guard !h.formedIn Binder.entering [nextOf Binder.entering (b 5) u8]
#guard h.formedIn Binder.entering [nextOf Binder.entering (u 5) u64]

def formal : Cx :=
  stateAtEntry cx (sigOf [("lo", u64, false), ("hi", u64, false), ("p", T.ref u64, true)])
def hp : HeaderInfo := { h with counted := h.counted.map fun c => { c with next := referentName "p" } }

#guard formal.WellFormed && (formal.formal? (referentName "p")).isSome
#guard ((formal.versionType (referentName "p") []).map asT) == some u64
#guard !hp.formedIn formal [formal]
#guard h.formedIn formal [nextOf formal (u 5) u64]

end EndpointTypes

/-! ## HeaderCoversEveryIteration: a counted binder's root whose version at entry is left

A root that leaves scope keeps its version at entry a node. Nothing relates
that node's content to the entry store once the root is gone, and an
ordinary root of the state is compared with it there (`RootAgreement`), so a
header that places such a root for its binder is asked a comparison no
premise gives: here the entry store holds 5 and the version left holds 7,
which `KeepsInputs` fixes. A declaration has refused this
(`State.placementFresh`, `PlacementDependency`), and `HeaderInfo.formedIn`
now does for a binder whose root the entering state does not have. -/

namespace ReusedBinderRoot

def h : HeaderInfo := Binder.h
def all : Cx := stateAtEntry cx (sigOf [("lo", u64, false), ("hi", u64, false), ("i", u64, false)])
def entering : Cx := all.applyAll [.leave "i"]
def next (st : Cx) : Cx := EndpointTypes.nextOf st (u 6) u64
def a : ArrivalAt cx := arriveCx [("lo", o 5), ("hi", o 9), ("i", o 5), ("j", o 5)]
def v (x : String) (own : Int) : SValuation :=
  val a [("entry lo", u 5), ("entry hi", u 9), ("entry i", u 7)] [(s!"L {x} value", o own)]

#guard entering.WellFormed && (next entering).WellFormed && entering.has (entryVerName "i")
#guard covers entering a (v "i" 5)
#guard [5, 7].all fun z => contentBad (header cx never entering h) a (v "i" z)
#guard !h.formedIn entering [next entering]

/-- The same loop with a binder of another name. -/
def hj : HeaderInfo :=
  { name := "L", writes := [("j", { path := [] })],
    counted := some { name := "j", root := "j", value := "L j value", ver := "L j version",
                      lower := "lo", upper := "hi", next := "i next" } }
#guard hj.formedIn entering [next entering]
#guard covers (header cx never entering hj) a (v "j" 5)
-- A binder whose root the entering state still has is compared there already.
#guard h.formedIn all [next all]

end ReusedBinderRoot

/-! ## HeaderInvariantsCovered: a counted binder's root of another type

The header gives the binder's root a version of the lower endpoint's type. A
name of the entering state may read that root already, and an invariant that
reads the name is derived with the version it has there. The setting below
gives a 64-bit integer value both types of that width, and a measure `len`
of 3 at `i64` and of 9 at `u64`. So `j.len <= 4` holds on entering, where
`j` is an `i64`, and not in the header's state, where the binder's version
has made `j` a `u64`. The derivation derives that clause and its measure's
definedness alone, and only in states where `j` is an `i64`, so it is sound.
`HeaderInfo.formedIn` now asks that a version the entering state gives the
binder's root has the endpoints' type. -/

namespace BinderRootType

def i64 : T := .int 64 true
def word : T → Bool | .int 64 _ => true | _ => false
def two : StateSetting :=
  { cx with
    toRelSetting := { setting with
      hasMeasure := fun (ty : T) m => m == "len" && word ty || tHasMeasure ty m
      measure := fun (ty : T) m w => match ty, m with
        | .int 64 true, "len" => some 3
        | .int 64 false, "len" => some 9
        | _, _ => tMeasure ty m w }
    typed := fun w (ty : T) => match ty, w with
      | .int 64 _, .int 64 _ z => fits i64 z && fits u64 z
      | _, _ => cxTyped w ty }

def isI64 (ty : two.Ty) : Bool := match (show T from ty) with | .int 64 true => true | _ => false

def entering (ty : T) : State two :=
  stateAtEntry two
    { fn := "f", params := [("lo", u64, false), ("hi", u64, false), ("j", ty, false)],
      contract := { params := ["lo", "hi", "j"], result := "result", requires := [], ensures := [] }, ctx := {} }
def h : HeaderInfo :=
  { name := "L", writes := [("j", { path := [] })],
    counted := some { name := "i", root := "j", value := "L i value", ver := "L i version",
                      lower := "lo", upper := "hi", next := "i next" },
    invariants := [.rel "short" (.cmp .le (.measure (n "j") "len") (lit 4))] }
def deriveLen (st : State two) : Obligation → Bool
  | .defined .headerInvariant _ (.measure (.name "j") "len") =>
    ((st.names.lookup "j").bind (st.versionType · [])).any isI64
  | .holds .headerInvariant _ (.rel (.cmp .le (.measure (.name "j") "len") (.lit _ _ 4))) _ =>
    ((st.names.lookup "j").bind (st.versionType · [])).any isI64
  | _ => false
def a : ArrivalAt two :=
  { store := storeOf [("lo", o 5), ("hi", o 9), ("j", o 5)], entry := storeOf [("lo", o 5), ("hi", o 9), ("j", o 5)],
    history := ([] : List Root), place := fun r => some (pl r), took := fun _ => none }
def v : SValuation :=
  { base := fun x => [("entry lo", u 5), ("entry hi", u 9), ("entry j", u 5)].lookup x,
    own := fun x => [("L i value", o 5)].lookup x, took := a.took, place := a.place }
def fails (st : State two) : List String := (checkCovers two st a v (fun _ => "")).problems

#guard (entering i64).WellFormed && (fails (entering i64)).isEmpty
#guard (headerRejection deriveLen h (entering i64) []).isNone
#guard frameReads two (pointFrame two (baseBatchState (entering i64) h) v a)
  ((baseBatchState (entering i64) h).readsFor h.stated)
#guard (fails (headerValues two deriveLen (entering i64) h)).isEmpty
#guard (fails (header two deriveLen (entering i64) h)).any (·.startsWith "the fact")
#guard !h.formedIn (entering i64) [] && h.formedIn (entering u64) []

end BinderRootType

/-! ## HeaderCoversEveryIteration: a summary of a formal's referent

A header summarizes a root that holds a reference, and gives its version
that reference. A range formal's referent is compared with its version as
the sequence the capture selects, which a reference is not. The setting's
sequences are types with a referent, as `StateLaws` allows, the range passed
is empty, and the place it starts at holds a reference that is no longer
valid: the entering state covers the arrival and `SummaryHolds` holds of it,
while the header's version of the referent has no parts to compare.
`HeaderInfo.formedIn` now asks that a summarized root is no formal's
referent. -/

namespace FormalSummary

def fReferent : T → Option T
  | .arr t => some t
  | t => tReferent t

def cxF : StateSetting := { cx with referent := fReferent }

def sigF : EntrySig cxF :=
  { fn := "f", params := [("p", T.ref (T.arr u64), true)], ranges := [("p", .contiguous)], ctx := {},
    contract := { params := ["p"], result := "out", requires := [], ensures := [] } }
def neverF : State cxF → Obligation → Bool := fun _ _ => false
def pointers : State cxF :=
  (stateAtEntry cxF sigF).applyAll
    [.lit "T" (u 1) u64, .declare "t" "t" "T" "t0", .own "Q" (T.arr u64), .declare "q" "q" "Q" "q0"]
def summary (r : String) : HeaderInfo :=
  { name := "L", writes := [], summaries := [(r, [{ root := "t", steps := [] }])] }
def h : HeaderInfo := summary (referentName "p")

def store : Store :=
  storeOf [("s", .ref (pl "t")), ("p", .range (pl "s").run []), ("t", o 1), ("q", .ref (pl "t"))]
def a : ArrivalAt cxF :=
  { store, entry := store, history := ([] : List Root),
    place := fun r => some (pl (if r == referentName "p" then "s" else r)), took := fun _ => none }
def v : SValuation :=
  { base := fun x => if x == entryVerName (referentName "p") then some (projectRange store []) else none,
    own := fun x => if x == "&p" then some (.range (pl "s").run []) else if x == "Q" then some (.ref (pl "t")) else none,
    took := a.took, place := a.place }
def problems (st : State cxF) (w : SValuation) : List String :=
  (checkCovers cxF st a w (fun _ => "")).problems
def supplied (h : HeaderInfo) : SValuation := h.withSummaries pointers a v

#guard sigF.formed && pointers.WellFormed && (pointers.formal? (referentName "p")).isSome
#guard (problems pointers v).isEmpty && summaryAgreement cxF pointers h (supplied h) a
#guard (problems (header cxF neverF pointers h) (supplied h)).any (·.startsWith "the root p^")
#guard !h.formedIn pointers []

-- An ordinary root that holds the same reference is summarized.
#guard (summary "q").formedIn pointers [pointers] && summaryAgreement cxF pointers (summary "q") (supplied (summary "q")) a
#guard (problems (header cxF neverF pointers (summary "q")) (supplied (summary "q"))).isEmpty

-- A reference that has ended may have been formed through a map's key, and
-- keeps the key's place. A value that is no reference is none.
def ended (x : Held) : ArrivalAt cxF :=
  { a with store := storeOf [("s", .ref (pl "t")), ("p", .range (pl "s").run []), ("t", o 1), ("q", x)] }
def agrees (x : Held) : Bool :=
  summaryAgreement cxF pointers (summary "q") ((summary "q").withSummaries pointers (ended x) v) (ended x)
#guard agrees (.ref (pl "t")) && agrees (.ref (pl "t") [pl "s"]) && !agrees (o 1)

end FormalSummary

/-! ## HeaderCoversEveryIteration: a formal's parameter that left the state

`UnwrittenKept` and the header's version of a written referent find a
formal's capture, and the arguments its observations take their positions
from, at the parameters' places in the entry store. While a state has a
parameter's root it says what the entry store holds there. A state whose
parameter `p` has left it does not, so the entering state below covers an
arrival that places `p` where the entry store holds another reference: the
comparison reads that reference's target, which the loop leaves alone, and
the header keeps the earlier content of the referent, which the loop
changed. `HeaderInfo.formedIn` now asks that the entering state has the root
of each parameter a formal reads. -/

namespace LeftParameter

def whole : Cx :=
  let st := stateAtEntry cx (sigOf [("p", T.ref u64, true)])
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [] }] }) }
def entering : Cx := whole.perform (.leave "p")
def h : HeaderInfo := { name := "L", writes := [] }
def next (st : Cx) : Cx := st.applyAll [.lit "two" (u 2) u64, .write "p^" [] (.value "two") "w1"]
def at_ (z : Int) : ArrivalAt cx :=
  { store := storeOf [("p", .ref (pl "obj")), ("obj", o z), ("q", .ref (pl "other")), ("other", o 5)],
    entry := storeOf [("p", .ref (pl "obj")), ("obj", o 1), ("q", .ref (pl "other")), ("other", o 5)],
    history := ([] : List Root),
    place := fun r => some (pl (if r == "p^" then "obj" else if r == "p" then "q" else r)), took := fun _ => none }
def v (z : Int) : SValuation := val (at_ z) [("entry p^", u 1)] [("&p", .ref (pl "obj"))]
/-- What the comparison of two iterations finds through the formal's capture. -/
def compared (z : Int) : List (Option Owned) :=
  entering.known.map fun (_, d) => ((at_ z).capture d).bind (captureContents (at_ z).store)

#guard entering.WellFormed && (next entering).WellFormed && (entering.formal? "p^").isSome
#guard covers entering (at_ 1) (v 1) && covers (next entering) (at_ 2) (v 2)
#guard covers (header cx never entering h) (at_ 1) (v 1)
#guard decide (compared 1 = [some (u 5)]) && decide (compared 2 = compared 1)
#guard contentBad (header cx never entering h) (at_ 2) (v 2)
#guard !h.formedIn entering [next entering]
-- The state that still has the parameter is formed, and covers no arrival
-- that places it elsewhere.
#guard h.formedIn whole [next whole] && contentBad whole (at_ 1) (v 1)

end LeftParameter

/-! ## HeaderCoversEveryIteration: a next-header input that observes other positions

A formal's observations take their positions from the arguments at entry
whose versions at entry the state has. A next-header input without that
version of a parameter observes the referent at another position, here at
the constant of the parameter's name, and says nothing of the position the
header observes, whose content the loop has written. `HeaderInfo.formedIn`
now asks that each next-header input has the version at entry of each
parameter a formal reads exactly where the entering state has it, at the
same type. -/

namespace EntryPosition

def entering : Cx :=
  let st := stateAtEntry cx (sigOf [("p", T.ref (T.arr u64), true), ("N", u64, false)])
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [.index "N"] }] }) }
def h : HeaderInfo := { name := "L", writes := [("p^", { path := [.index "k"] })] }
def kept : Cx :=
  entering.applyAll [.lit "zero" (u 0) u64, .write "N" [] (.value "zero") "n1", .write "p^" [] .effect "w1"]
def without : Cx := { kept with nodes := kept.nodes.filter (·.name != "entry N") }
def retyped : Cx :=
  { kept with nodes := kept.nodes.map fun n => if n.name == "entry N" then { n with ty := u8 } else n }
def good : Owned := arrV [1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- The first slot holds no value of the element type. -/
def bad : Owned := .fullArray (.int 8 false 1 :: List.replicate 8 (u 1))
def at_ (w : Owned) : ArrivalAt cx :=
  { store := storeOf [("p", .ref (pl "obj")), ("obj", .owned w), ("N", o 0)],
    entry := storeOf [("p", .ref (pl "obj")), ("obj", .owned good), ("N", o 0)], history := ([] : List Root),
    place := fun r => some (pl (if r == "p^" then "obj" else r)), took := fun _ => none }
def v (w : Owned) : SValuation :=
  val (at_ w) [("entry p^", good), ("entry N", u 0)] [("&p", .ref (pl "obj")), ("w1", .owned w), ("L p^", .owned w)]

#guard entering.WellFormed && without.WellFormed && retyped.WellFormed && kept.WellFormed
#guard covers entering (at_ good) (v good) && covers (header cx never entering h) (at_ good) (v good)
#guard covers without (at_ bad) (v bad)
#guard decide (headerOverlay cx false good bad (T.arr u64) [{ path := [.index "k"] }] = bad)
#guard contentBad (header cx never entering h) (at_ bad) (v bad)
#guard !h.formedIn entering [without] && !h.formedIn entering [retyped]
-- The formal's parameters alone refuse them.
#guard [without, retyped].all fun s => h.formedIn { entering with known := [] } [{ s with known := [] }]
-- An input that keeps the version observes the header's position.
#guard h.formedIn entering [kept] && contentBad kept (at_ bad) (v bad)
#guard covers kept (at_ good) (v good)

/-- A parameter no name reads any more, whose root a second formal claims:
the referent of `q` has its type. -/
def hidden (second : Bool) : Cx :=
  let st := stateAtEntry cx (sigOf [("p", T.ref (T.arr u64), true), ("N", u64, false), ("q", T.ref u64, true)])
  { st with
    names := st.names.filter (·.1 != "N")
    known := st.known ++ if second then (st.known.filter (·.1 == "q^")).map fun (_, d) => ("N", d) else [] }
#guard (hidden true).known.length == 3 && (hidden true).WellFormed && !h.formedIn (hidden true) []
#guard (hidden false).WellFormed && h.formedIn (hidden false) []

end EntryPosition

/-! ## The overlay's agreement of observations: the tag of an overlaid element sequence

At a type whose slots are its own parts, the overlay by an index took the
parts, and so their number, from the later content and the tag from the
earlier one. Where a layout query reads both, as `StateLaws.layout_stable`
allows, two contents that agree on an observation gave an overlay that
agreed with neither. A place that ends at a subscript now stands for the whole
sequence, which the overlay takes from the later content, its tag included. -/

namespace OverlaidTag

def cxTag : StateSetting :=
  { cx with slot := fun t w z => if w.tag? == some 0 && w.partCount == 3 then none else tSlot t w z }
def ty : cxTag.Ty := T.projection u64
def before : Owned := .agg false 0 (Parts.ofList [some (u 1), some (u 2)])
def after : Owned := .agg false 1 (Parts.ofList [some (u 1), some (u 2), some (u 3)])
def seen (w : Owned) : List ObservedPart :=
  observePath cxTag (fun _ => none) [.index 0] [] ty (some w) false

#guard seen before == seen after
#guard seen (headerOverlay cxTag false before after ty [{ path := [.index "i"] }]) == seen after

end OverlaidTag

/-! ## The overlay's agreement of observations: the elements of two groups

A row may name one element through two selectors, with another path below it
for each. The observation of a group of elements does not give their number,
so in one list of both groups' parts an element of the first can stand for
one of the second. Here a range formal's group `a` of the later content
`after` selects element 5, which the range does not have, and element 0, and
its group `b` nothing; the earlier content's groups select nothing and the
same two elements in the other order. Each content's element shows the one
part of its `hi` at the subscript the tag of that `hi` maps there, 0 or 1, so
the joined lists are equal. The loop changes `hi`, so the overlay has the
later one, whose tag maps subscript 0, and its group `b` asks for subscript 1,
which it does not have. `formalAgreement` and `UnwrittenKept` compare each region's
observations with their own (`observedEach`), by which the two contents
differ. -/

namespace UncountedGroup

/-- The field `hi` of an element is a sequence whose parts are its own. -/
def gField : T → String → Option (Nat × T)
  | .pair, "hi" => some (1, .arr u64)
  | t, f => tField t f

def gSlotsPath : T → Path
  | .arr _ => []
  | t => tSlotsPath t

def gSlot : T → Owned → Int → Option Nat
  | .arr _, w, z => if (w.tag? == some 0 && z == 0) || (w.tag? == some 1 && z == 1) then some 0 else none
  | t, w, z => tSlot t w z

def gOffsets : T → Owned → SRowSelection → (String → Option Int) → Option (List Nat)
  | .projection _, w, .window s, _ =>
    match w.tag?, s with
    | some 0, "a" => some [5, 0]
    | some 1, "b" => some [0, 5]
    | _, _ => some []
  | _, _, _, _ => none

/-- The two subscripts below the groups, as named constants. -/
def gConstant : String → Option (T × Option Int)
  | "zero" => some (u64, some 0)
  | "one" => some (u64, some 1)
  | _ => none

def cxGroup : StateSetting :=
  { cx with field := gField, slotsPath := gSlotsPath, slot := gSlot, rowSlots := gOffsets,
            constant := gConstant, measurePath := fun _ _ _ => none }

def ty : cxGroup.Ty := T.projection T.pair
/-- One element, whose `lo` is `lo` and whose `hi` has the tag `inner` and holds 3. -/
def of (outer inner : Nat) (lo : Int) : Owned :=
  .agg false outer (Parts.ofList [some (.agg false 0 (Parts.ofList
    [some (u lo), some (.agg false inner (Parts.ofList [some (u 3)]))]))])
def before : Owned := of 1 1 2
def after : Owned := of 0 0 8
def d : FormalReads :=
  { parameter := "p", capture := "&p", mode := some .contiguous, params := ["p"], byValue := [], result := "result",
    reads := [{ path := [], selection := .window "a", suffix := [.field "hi", .index "zero"] },
              { path := [], selection := .window "b", suffix := [.field "hi", .index "one"] }],
    writes := [], requirements := [], postconditions := [] }
def seen (w : Owned) : List (List ObservedPart) :=
  observedEach ({} : State cxGroup) d [] (storeOf []) ty (some w)
def over (e : Owned) : Owned := headerOverlay cxGroup true e after ty [{ path := [.index "i", .field "hi"] }]

#guard over before == of 1 0 2
#guard (seen before).flatten == (seen after).flatten && (seen (over before)).flatten != (seen after).flatten
#guard seen before != seen after
-- Contents whose groups select the same slots agree, and so does the overlay.
#guard seen (of 0 0 2) == seen after && seen (over (of 0 0 2)) == seen after

end UncountedGroup

/-! ## JoinKeepsCovered under the revised STATE-4: a type range of a value of a branch not taken

The revised STATE-4 computes an input's supremum with the ranges of the
types of the connected values. `n` is, as in `UntakenValue`, the read of a
payload that only the first input of the join `K` makes, and `x < n` a fact
under that input's literal; the fork also holds `x <= 3`, and the first
input of the join `J` sets `x` to a value of its own at most 7. The state
form `x - n` in the earlier model had the supremum 7 in the first input and 3 in the second, with
`n`'s range, so the join recorded `x - n <= 7` with no condition. At an
arrival that took `K`'s other input, `n` has no content and the bound has no
truth value: the join's state does not cover the arrival its second input's
state covers. The literal reading of `LiteralBound` plays no part, the value
written being a value of its own. -/

namespace UntakenRange

open UntakenValue (cxI CxI sigI a v probsI)

def base : CxI := (stateAtEntry cxI sigI).applyAll [.read "vx" "x" []]
def onBranch : CxI :=
  base.applyAll [.read "n" "s" [.payload "Branch" "t"], .row "lt" "<" ["vx", "n"] T.bool, .branch "lt" true "below"]
def fork : CxI := (join cxI "K" base [onBranch, base]).addFact "small" [] (.rel (.cmp .le (n "vx") (lit 3))) .branch
def wrote : CxI :=
  (fork.applyAll [.own "z" u64, .write "x" [] (.value "z") "x1"]).addFact "seven" [] (.rel (.cmp .le (n "z") (lit 7))) .branch
def joined : CxI := join cxI "J" fork [wrote, fork]

#guard (probsI fork).isEmpty
#guard joinFormed "J" fork [wrote, fork] && fork.WellFormed && wrote.WellFormed
#guard (contentIn (evalAll cxI v joined) "n").isNone
-- The fact `x < n`, under `K`'s literal, gives no state form, so no bound
-- names `n`, and the joined state covers the arrival.
#guard !(joined.facts.any fun f => f.source == .join && f.stated.names.contains "n")
#guard (probsI joined).isEmpty

end UntakenRange

/-! ## State.WellFormed: a node with a named const's name

A fact reads a named const by its name. A state with no node of that name
reads the const there, and a state that extends it with a value of that name
reads the value instead: under one valuation and one pair of stores the
facts of the larger state hold and a fact of the smaller does not. So the
facts of a state that extends another do not give the other's
(`factsHold_of_extends`), which `UninhabitedBodyDerivesAll` reads of the
entry state's facts in every state of the body. `State.WellFormed` now asks
that no node have the name of a named const, `State.fresh` keeps an act from
making one, and `StateLaws.const_names` keeps every transfer from making one.
-/

namespace ConstNamedNode

/-- A fact over the named const `N`, which folds to 8. -/
def st : Cx := ({} : Cx).addFact "claim" [] (.rel (.cmp .eq (n "N") (lit 5))) .entry
/-- `st` with a value named `N`. -/
def st' : Cx := st.applyAll [.lit "N" (u 5) u64]
def v : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }

def holdsAll (s : Cx) : Bool :=
  s.facts.all fun f =>
    decideStated cx.toRelSetting (frameOf cx s (evalAll cx v s) {} {} ([] : List Root)) f.stated

-- `st` extends to `st'`: `st` has no node and no join, and its one fact,
-- which has no condition, is a fact of `st'`. With no store holding `N`,
-- the fact reads 8 in `st` and the value 5 in `st'`.
#guard st.nodes.isEmpty && st'.facts.any (·.id == "claim") && (cx.constant "N").isSome
#guard holdsAll st' && !holdsAll st
#guard st.WellFormed && !st'.WellFormed
#guard !(st'.nodes.all fun m => (cx.constant m.name).isNone)
#guard !(Act.lit "N" (u 5) u64 : Act cx).formedIn st

/-- The value under a name no const has: the fact reads the const in both
states. -/
def stGood : Cx := st.applyAll [.lit "k" (u 5) u64]

#guard (Act.lit "k" (u 5) u64 : Act cx).formedIn st && stGood.WellFormed
#guard holdsAll stGood == holdsAll st

end ConstNamedNode

/-! ## State.WellFormed: a range that reads a later binder's variable

A range clause reads each binder's range with the binders before it bound.
A read in a range of the variable of its own binder or of a later one reads
the root of that name, and `Stated.names` leaves that name out with the
bound variables, so nothing asks it to be a value of the state. A state with
no node of that name gives the range no end, and a state that extends it
with a value of that name gives it one: the facts of the larger state hold
and the fact of the smaller does not, under one valuation and one pair of
stores (`factsHold_of_extends`). `State.WellFormed` now asks each fact's
binders to read only the variables of the binders before them
(`Stated.scoped`). -/

namespace UnscopedBinder

/-- For every `j` from 0 below `i` and every `i` from 0 below 1, `j < 0`:
the range of `j` reads `i`, which the binder after it binds. -/
def clause : Stated :=
  .range { name := "late",
           binders := [{ var := "j", lo := lit 0, hi := n "i" }, { var := "i", lo := lit 0, hi := lit 1 }],
           guards := [], concl := [.cmp .lt (n "j") (lit 0)] }
def st : Cx := ({} : Cx).addFact "claim" [] clause .entry
/-- `st` with a value named `i`, 0. -/
def st' : Cx := st.applyAll [.lit "i" (u 0) u64]
def v : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }

def holdsAll (s : Cx) : Bool :=
  s.facts.all fun f =>
    decideStated cx.toRelSetting (frameOf cx s (evalAll cx v s) {} {} ([] : List Root)) f.stated

-- `st` extends to `st'` as in `ConstNamedNode`. In `st` the range of `j`
-- reads `i` with no binder, node or const of that name, so it has no end;
-- in `st'` it reads the value 0, so it is empty.
#guard st.nodes.isEmpty && st'.facts.any (·.id == "claim")
#guard holdsAll st' && !holdsAll st
#guard clause.names.isEmpty && !clause.scoped
#guard !st.WellFormed && !st'.WellFormed

/-- The binders in the other order: the range of `j` reads `i`, which the
binder before it binds, in both states. -/
def good : Stated :=
  .range { name := "late",
           binders := [{ var := "i", lo := lit 0, hi := lit 1 }, { var := "j", lo := lit 0, hi := n "i" }],
           guards := [], concl := [.cmp .lt (n "j") (lit 0)] }
def stGood : Cx := ({} : Cx).addFact "claim" [] good .entry
def stGood' : Cx := stGood.applyAll [.lit "i" (u 0) u64]

#guard good.scoped && stGood.WellFormed && stGood'.WellFormed
#guard holdsAll stGood && holdsAll stGood'

end UnscopedBinder

/-! ## JoinBoundsHold: a state form from a fact under a condition

The earlier join took a state form from every fact at its fork,
whatever the fact's condition. The fork holds `x < y` under the first input
of an earlier join `K`, and with no condition `x >= 2` and `y <= 9`. The
first input of the join `J` sets `x` to a value at most 2 and `y` to a value
at least 9, so `J` records that the joined `x` is at most the old and the
joined `y` at least the old: the state form of `x < y` has the margin 0, and
`J` records it over the joined values with no condition, and carries it. At
an arrival that took `K`'s other input, with `x` at 5 and `y` at 3, and `J`'s
second input, every value the bound names has a content and the bound is
false. The new checker's join takes no form from a fact under a join's
condition (`stated` of `derive/join.rs` gives none for `Fact::Guarded`). -/

namespace ConditionalFact

open UntakenValue (cxI CxI)

def sigC : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false), ("y", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x", "y"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : CxI :=
  ((((stateAtEntry cxI sigC).applyAll [.read "vx" "x" [], .read "vy" "y" []]).addFact
    "xLow" [] (.rel (.cmp .ge (n "vx") (lit 2))) .branch).addFact
    "yHigh" [] (.rel (.cmp .le (n "vy") (lit 9))) .branch).addFact
    "ordered" [{ join := "K", input := 0 }] (.rel (.cmp .lt (n "vx") (n "vy"))) .branch
def moved : CxI :=
  ((fork.applyAll [.own "a" u64, .write "x" [] (.value "a") "x1", .own "b" u64,
    .write "y" [] (.value "b") "y1"]).addFact
    "aLow" [] (.rel (.cmp .le (n "a") (lit 2))) .branch).addFact
    "bHigh" [] (.rel (.cmp .ge (n "b") (lit 9))) .branch
def joined : CxI := join cxI "J" fork [moved, fork]

/-- An arrival that took the second input of both joins, `x` at 5 and `y` at 3. -/
def a : ArrivalAt cxI :=
  { store := storeOf [("x", o 5), ("y", o 3)], entry := storeOf [("x", o 5), ("y", o 3)],
    history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "K" || j == "J" then some 1 else none }
def v : SValuation :=
  { base := fun x => [("entry x", u 5), ("entry y", u 3)].lookup x, own := fun _ => none, took := a.took,
    place := a.place }

def probsC (st : CxI) : List String := (checkCovers cxI st a v (fun _ => "")).problems

/-- Whether a list of names holds both joined values. -/
def both (xs : List String) : Bool := xs.contains "J x value" && xs.contains "J y value"

#guard (probsC fork).isEmpty
#guard joinFormed "J" fork [moved, fork] && fork.WellFormed && moved.WellFormed
#guard !basisContradictory cxI fork
#guard ["J x value", "J y value"].all fun x => (contentIn (evalAll cxI v joined) x).isSome
-- The fact under `K`'s literal gives no state form: no bound and no carried
-- form names both joined values, and the joined state covers the arrival.
#guard !(joined.facts.any fun f => f.source == .join && both f.stated.names)
#guard !(joined.carried.any fun c => both c.rel.names)
#guard (probsC joined).isEmpty

end ConditionalFact

/-! ## JoinKeepsCovered: an arm form over a value of a branch not taken

`n` is, as in `UntakenValue`, the read of a payload that only the first input
of the join `K` makes. No fact of the fork with no condition names it, and no
root is written between the fork and the join `J`, so `J` has no state form.
The first input of `J` branches on `x < n`: the comparison is an arm form
over values the fork has. With `n`'s type range each input has the supremum
3 of `x - n`, so `J` records `x - n <= 3` with no condition, and at an
arrival that took `K`'s other input `n` has no content. -/

namespace ArmOverUntaken

open UntakenValue (cxI CxI sigI a v probsI)

def base : CxI := (stateAtEntry cxI sigI).applyAll [.read "vx" "x" []]
def onBranch : CxI :=
  base.applyAll [.read "n" "s" [.payload "Branch" "t"], .row "lt" "<" ["vx", "n"] T.bool, .branch "lt" true "below"]
def fork : CxI := (join cxI "K" base [onBranch, base]).addFact "small" [] (.rel (.cmp .le (n "vx") (lit 3))) .branch
def compared : CxI := fork.applyAll [.row "lt2" "<" ["vx", "n"] T.bool, .branch "lt2" true "again"]
def joined : CxI := join cxI "J" fork [compared, fork]

#guard (probsI fork).isEmpty
#guard joinFormed "J" fork [compared, fork] && fork.WellFormed && compared.WellFormed
#guard fork.actsFormed [.row "lt2" "<" ["vx", "n"] T.bool, .branch "lt2" true "again"]
#guard !(fork.facts.any fun f => f.cond.isEmpty && f.stated.names.contains "n")
#guard compared.facts.any fun f => f.id == "again" && f.cond.isEmpty
#guard (contentIn (evalAll cxI v joined) "n").isNone
#guard joined.facts.any fun f => f.source == .join && f.cond.isEmpty && f.stated.names.contains "n"
-- The frame of the state's values reads `n` at the least value of its
-- type's range, so the bound holds, and the joined state covers the arrival.
#guard (probsI joined).isEmpty

end ArmOverUntaken

/-! ## ValuesForCovered: a name whose root holds no value

`valuesFor` reads each name whole from its root's version and gives the read
its type's facts with no condition. `s` was consumed, so its root holds no
value and its version has no content: the state covers the arrival, and
after `valuesFor` reads `s` the read's type fact names a value with no
content. `ValuesForCovered` takes that the reads hold values (`HeldAt`),
which is false here and holds where `s` was not consumed. -/

namespace UnheldRoot

def st : Cx := (stateAtEntry cx (sigOf [("s", T.insn, false)])).applyAll [.write "s" [] .consumed "s1"]

/-- An arrival whose store holds nothing at `s`, which held a `Jump` at the
activation's entry. -/
def a : ArrivalAt cx :=
  { store := storeOf [], entry := storeOf [("s", .owned (jump 4))], history := ([] : List Root),
    place := fun r => some (pl r), took := fun _ => none }
def v : SValuation := val a [("entry s", jump 4)]

#guard st.WellFormed
#guard covers st a v
#guard (st.valuesFor ["s"]).1.has "v s1"
#guard !heldAt cx st a ["s"]
#guard !(covers (st.valuesFor ["s"]).1 a v)
#guard (probs (st.valuesFor ["s"]).1 a v).all (·.startsWith "the fact v s1:type")

/-- `s` not consumed, holding a `Jump` at the arrival. -/
def kept : Cx := stateAtEntry cx (sigOf [("s", T.insn, false)])
def aKept : ArrivalAt cx := { a with store := storeOf [("s", .owned (jump 4))] }

#guard heldAt cx kept aKept ["s"]
#guard covers kept aKept v && covers (kept.valuesFor ["s"]).1 aKept v

end UnheldRoot

/-! ## The statements that take `DerivesSound`: a name no fact has read

Part L7's `DerivationSound` asks what a derivation derives in a state to hold
in every frame the state describes. The entry state of a function reads only
the parameters its requirements name, so with no requirement it has no fact,
and it describes the frame with no root, under the valuation that gives no
version a content. The one derivation reads the names an obligation
reads and takes their types' ranges, so it derives `i >= 0` there, and in
that frame the obligation has no truth value: `DerivationSound` is false of
the one derivation, and of any derivation that derives a type's range of
a name the state has not read. `DerivesSound` asks it only of a described
frame in which the obligation's reads of roots reach what the frame holds
(`frameReads`): false of the frame with no root, true of the frame with the
parameters' roots, where the relation holds. With the requirement `i <= n`
the entry state reads both parameters, the type facts of their reads name
values with no content in that frame, and the state does not describe it. -/

namespace UnreadName

def sigN : EntrySig stSetting :=
  { fn := "f", params := ([("i", u64, false), ("n", u64, false)] : List (String × T × Bool)),
    contract := { params := ["i", "n"], result := "result", requires := [], ensures := [] }, ctx := {} }

def st : St := stateAtEntry stSetting sigN

/-- The frame with no root, and the valuation that gives no version a
content and no root a place. -/
def bare : RelFrame stSetting.toRelSetting :=
  { entry := storeOf [], now := storeOf [], history := ([] : List Root), roots := [] }
def v0 : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }

def low : Stated := .rel (.cmp .ge (n "i") (lit 0))

#guard st.facts.isEmpty
#guard derives st (.holds .localInvariant 0 low none)
#guard (modelsProblems st bare v0).isEmpty
#guard !decideStated stSetting.toRelSetting bare low
#guard !frameReads stSetting bare (Obligation.rootReads (.holds .localInvariant 0 low none))

/-- The frame with the parameters' roots, `i` holding 3 and `n` 5, and the
valuation that gives their versions those contents. -/
def params : RelFrame stSetting.toRelSetting :=
  { entry := storeOf [("i", o 3), ("n", o 5)], now := storeOf [("i", o 3), ("n", o 5)],
    history := ([] : List Root), roots := [entryOf "i" u64 (o 3), entryOf "n" u64 (o 5)] }
def vP : SValuation :=
  { base := fun x => [("entry i", u 3), ("entry n", u 5)].lookup x, own := fun _ => none,
    took := fun _ => none, place := fun r => some (pl r) }

#guard (modelsProblems st params vP).isEmpty
#guard frameReads stSetting params (Obligation.rootReads (.holds .localInvariant 0 low none))
#guard decideStated stSetting.toRelSetting params low

/-- The function with the requirement `i <= n`. -/
def ordered : Stated := .rel (.cmp .le (n "i") (n "n"))
def stR : St := stateAtEntry stSetting { sigN with contract := { sigN.contract with requires := [ordered] } }

#guard stR.has "v entry i" && stR.has "v entry n"
#guard (modelsProblems stR bare v0).any (·.startsWith "the fact v entry i:type")
#guard (modelsProblems stR bare v0).any (·.endsWith "names a value with no content")
#guard !decideStated stSetting.toRelSetting bare ordered

end UnreadName

/-! ## ValuesForCovered: a root whose content is no value of its type's range

`CoversUnder` and `StoreTyped` ask a root's content to be a value of its
version's type only where it is an owned value, and a write of a call's
effect row may leave any content (`WriteGives`). After such a write to a `u8`
root that leaves a reference there, the state covers the arrival; `valuesFor`
then reads `x` whole and gives the read its type's facts, which have no truth
value of a reference. -/

namespace EffectContent

def st : Cx := (stateAtEntry cx (sigOf [("x", u8, false)])).applyAll [.write "x" [] .effect "x1"]

/-- An arrival whose store holds a reference at `x`, which held 1 at the
activation's entry. -/
def a : ArrivalAt cx :=
  { store := storeOf [("x", .ref (pl "obj")), ("obj", o 1)], entry := storeOf [("x", .owned (.int 8 false 1))],
    history := ([] : List Root), place := fun r => some (pl r), took := fun _ => none }
def v : SValuation := val a [("entry x", .int 8 false 1)] [("x1", .ref (pl "obj"))]

#guard st.WellFormed
#guard (st.valuesFor ["x"]).1.has "v x1"
-- The store holds a reference at a `u8` root: the state does not cover the
-- arrival, by the root's type, and so the write's `StoreTyped` fails.
#guard !covers st a v
#guard (probs st a v).any (· == "the root x does not hold a value of its version's type")

/-- The write that leaves an integer of the type there, 7. -/
def aInt : ArrivalAt cx :=
  { a with store := storeOf [("x", .owned (.int 8 false 7))] }
def vInt : SValuation := val aInt [("entry x", .int 8 false 1)] [("x1", .owned (.int 8 false 7))]

#guard covers st aInt vInt && covers (st.valuesFor ["x"]).1 aInt vInt

end EffectContent

/-! ## JoinKeepsCovered: a value of its own that only a branch not taken makes

`m` is a value of its own of the type `u8` that only the first input of the
join `K` makes, so at an arrival that took `K`'s other input its type's facts
are not asked and the valuation gives it any content. The fork holds
`x >= 5`, and the first input of the join `J` branches on `m < x`: the
comparison is an arm form over values the fork has, and with `m`'s type
range each input has the supremum 250 of `m - x`, which `J` records with no
condition. With 300 and with a reference the old model failed to cover
the arrival. Both contents are outside the range of `u8`, so the frame
now reads the least value in both cases. -/

namespace UntakenOwn

open UntakenValue (cxI CxI)

/-- `UntakenValue`'s parameters with `x` of the type `u8`, that of `m`, which the
comparison `m < x` takes [OP-17]. -/
def sigI : EntrySig cxI :=
  { fn := "f", params := ([("x", u8, false), ("s", T.insn, false)] : List (String × T × Bool)),
    contract := { params := ["x", "s"], result := "result", requires := [], ensures := [] }, ctx := {} }

/-- The content of `x`, 9. -/
def nine : Owned := .int 8 false 9

def base : CxI := (stateAtEntry cxI sigI).applyAll [.read "vx" "x" []]
def onBranch : CxI := base.applyAll [.own "m" u8]
def fork : CxI := (join cxI "K" base [onBranch, base]).addFact "big" [] (.rel (.cmp .ge (n "vx") (lit 5))) .branch
def compared : CxI := fork.applyAll [.row "lt" "<" ["m", "vx"] T.bool, .branch "lt" true "below"]
def joined : CxI := join cxI "J" fork [compared, fork]

/-- An arrival that took the second input of both joins, `x` at 9. -/
def a : ArrivalAt cxI :=
  { store := storeOf [("x", .owned nine), ("s", .owned (jump 4))],
    entry := storeOf [("x", .owned nine), ("s", .owned (jump 4))],
    history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "K" || j == "J" then some 1 else none }

/-- The valuation that gives `m` the content `h`. -/
def vWith (h : Held) : SValuation :=
  { base := fun x => [("entry x", nine), ("entry s", jump 4)].lookup x,
    own := fun x => if x == "m" then some h else none, took := a.took, place := a.place }
def probsO (st : CxI) (h : Held) : List String := (checkCovers cxI st a (vWith h) (fun _ => "")).problems

def big : Held := .owned (.int 8 false 300)
def aRef : Held := .ref (pl "obj")

#guard (probsO fork big).isEmpty && (probsO fork aRef).isEmpty
#guard joinFormed "J" fork [compared, fork] && fork.WellFormed && compared.WellFormed
#guard fork.actsFormed [.row "lt" "<" ["m", "vx"] T.bool, .branch "lt" true "below"]
#guard joined.facts.any fun f => f.source == .join && f.cond.isEmpty && f.stated.names.contains "m"
-- Neither content lies in `u8`'s range, so `m` has none of its own under
-- either valuation, the frame reads it at 0, and the joined state covers the
-- arrival under both.
#guard (contentIn (evalAll cxI (vWith big) joined) "m").isNone && (contentIn (evalAll cxI (vWith aRef) joined) "m").isNone
#guard (probsO joined big).isEmpty && (probsO joined aRef).isEmpty

end UntakenOwn

/-! ## JoinKeepsCovered: a joined binding that holds no value on the input taken

The earlier join gave each joined integer binding a joined value,
the read of the joined version, with its type's facts with no condition. The
first input consumes `x` and the second writes 1 to it. At an arrival that
took the first input the store holds nothing at `x`, which that input's
state covers; the joined version has no content there, so the joined value
has none and its type's facts have no truth value. A write that leaves no
value gives a version with no content under every valuation, so no other
valuation could cover the arrival. The join now leaves the value out. -/

namespace JoinedUnheld

def fork : Cx := stateAtEntry cx (sigOf [("x", u64, false)])
def gone : Cx := fork.applyAll [.write "x" [] .consumed "x1"]
def kept : Cx := fork.applyAll [.lit "one" (u 1) u64, .write "x" [] (.value "one") "x2"]
def joined : Cx := join cx "J" fork [gone, kept]

/-- An arrival that took the first input: the store holds nothing at `x`,
which held 3 at the activation's entry. -/
def a : ArrivalAt cx :=
  { store := storeOf [], entry := storeOf [("x", o 3)], history := ([] : List Root),
    place := fun r => some (pl r), took := fun j => if j == "J" then some 0 else none }
def v : SValuation := val a [("entry x", u 3)]

#guard joinFormed "J" fork [gone, kept] && gone.WellFormed && kept.WellFormed
#guard covers gone a v
-- `gone` holds no value of `x` at its end, so the join makes no joined value
-- of `x`; the fork names no value of `x`, so no bound names one; and the
-- joined state covers the arrival.
#guard !joined.has "J x value"
#guard !(joined.facts.any (·.source == .join))
#guard covers joined a v

/-- Each input holds a value of `x` at its end with its type's facts with no
condition: the first writes 2 to it. -/
def wrote : Cx := fork.applyAll [.lit "two" (u 2) u64, .write "x" [] (.value "two") "x1"]
def joinedBoth : Cx := join cx "J" fork [wrote, kept]
def aBoth : ArrivalAt cx := { a with store := storeOf [("x", o 2)] }

#guard joinFormed "J" fork [wrote, kept] && wrote.WellFormed
#guard covers wrote aBoth v
#guard joinedBoth.has "J x value" && sameHeld (contentIn (evalAll cx v joinedBoth) "J x value") (some (o 2))
#guard covers joinedBoth aBoth v

end JoinedUnheld

/-! ## JoinKeepsCovered: a joined measure of a part the arrival does not have

The earlier join made a joined value for a measure that every remaining
input names along a path of a joined root's version, and gave it its type's
facts with no condition. Each input of the join `J` writes `rows` and then,
on one input of a join of its own, reads `rows[i]` and its `len`. At an
arrival that took `J`'s first input and, in it, the input of `K` that reads
nothing, `i` is 5 and `rows` has two rows: the first input's state covers
the arrival, its read of `rows[5]` and that read's `len` being facts under
the input of `K` not taken. The joined `rows[i]` has no content there, so
the current join leaves that measure out because neither input has
an unconditional type fact for it. -/

namespace UnreadPart

open UntakenValue (cxI CxI)
open MeasurePlace (measures)

def sigU : EntrySig cxI :=
  { fn := "f", params := ([("rows", T.arr (T.arr u64), false), ("i", u64, false)] : List (String × T × Bool)),
    contract := { params := ["rows", "i"], result := "result", requires := [], ensures := [] }, ctx := {} }

/-- Two rows, of two elements and of one, and one row of three. -/
def rowsA : Owned := .fullArray [arrV [1, 2], arrV [3]]
def rowsB : Owned := .fullArray [arrV [1, 2, 3]]

def base : CxI := (stateAtEntry cxI sigU).applyAll [.read "vi" "i" []]
def wroteA : CxI := base.applyAll [.lit "A" rowsA (T.arr (T.arr u64)), .write "rows" [] (.value "A") "rows1"]
def readA : CxI := (wroteA.applyAll [.read "rowA" "rows" [.index "vi"]]).measureOf "lenA" "rowA" "len"
def afterK : CxI := join cxI "K" wroteA [readA, wroteA]
def wroteB : CxI := base.applyAll [.lit "B" rowsB (T.arr (T.arr u64)), .write "rows" [] (.value "B") "rows2"]
def readB : CxI := (wroteB.applyAll [.read "rowB" "rows" [.index "vi"]]).measureOf "lenB" "rowB" "len"
def afterL : CxI := join cxI "L" wroteB [readB, wroteB]
def joined : CxI := join cxI "J" base [afterK, afterL]

/-- An arrival that took the first input of `J` and the second of `K`: `i`
is 5, and `rows`, which held the same rows at the activation's entry, has
two. -/
def a : ArrivalAt cxI :=
  { store := storeOf [("rows", .owned rowsA), ("i", o 5)], entry := storeOf [("rows", .owned rowsA), ("i", o 5)],
    history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "J" then some 0 else if j == "K" then some 1 else none }
def v : SValuation :=
  { base := fun x => [("entry rows", rowsA), ("entry i", u 5)].lookup x, own := fun _ => none, took := a.took,
    place := a.place }
def probsU (st : CxI) : List String := (checkCovers cxI st a v (fun _ => "")).problems

#guard (probsU afterK).isEmpty
#guard joinFormed "J" base [afterK, afterL] && afterK.WellFormed && afterL.WellFormed
-- Each input reads the measure only under a literal of its own join, so the
-- join makes no joined value of it; the fork reads no measure of `rows`, so
-- no bound names one; and the joined state covers the arrival.
#guard !(measures joined).contains "J rows[vi] value.len"
#guard (probsU joined).isEmpty

/-- Each input reads `rows[i]` and its `len` with no condition, at an
arrival where `i` is 1. -/
def joinedRead : CxI := join cxI "J" base [readA, readB]
def aRead : ArrivalAt cxI :=
  { a with store := storeOf [("rows", .owned rowsA), ("i", o 1)], entry := storeOf [("rows", .owned rowsA), ("i", o 1)],
           took := fun j => if j == "J" then some 0 else none }
def vRead : SValuation :=
  { base := fun x => [("entry rows", rowsA), ("entry i", u 1)].lookup x, own := fun _ => none, took := aRead.took,
    place := aRead.place }

#guard joinFormed "J" base [readA, readB] && readA.WellFormed && readB.WellFormed
#guard (checkCovers cxI readA aRead vRead (fun _ => "")).problems.isEmpty
#guard (measures joinedRead).contains "J rows[vi] value.len"
#guard (contentIn (evalAll cxI vRead joinedRead) "J rows[vi] value.len").isSome
#guard (checkCovers cxI joinedRead aRead vRead (fun _ => "")).problems.isEmpty

end UnreadPart

/-! ## The statements that take `DerivesSound`: a root's content outside its type's range

`ModelsUnder` asked of a root of the frame that it holds its version's
content, with the version's type, and nothing of that content's type. The
entry state of `f(i: u8)` with no requirement has no fact, so it described
the frame whose root `i` holds 300, under the valuation that gives `entry i`
that content. The one derivation derives `i <= 255` there from the
range of `i`'s type, and the relation is false in that frame. It holds in
the frame whose root holds 7. `ModelsUnder` now asks each root of the frame,
and what the frame's stores hold at each root's place, to be a value of its
type (`typedHeld`). -/

namespace IllTypedFrame

def sigT : EntrySig stSetting :=
  { fn := "f", params := ([("i", u8, false)] : List (String × T × Bool)),
    contract := { params := ["i"], result := "result", requires := [], ensures := [] }, ctx := {} }

def st : St := stateAtEntry stSetting sigT

/-- The frame whose root `i` holds `z`, between stores that hold it at `i`'s
place, and the valuation that gives `entry i` that content. -/
def frameWith (z : Int) : RelFrame stSetting.toRelSetting :=
  { entry := storeOf [("i", .owned (.int 8 false z))], now := storeOf [("i", .owned (.int 8 false z))],
    history := ([] : List Root), roots := [entryOf "i" u8 (.owned (.int 8 false z))] }
def vWith (z : Int) : SValuation :=
  { base := fun x => if x == "entry i" then some (.int 8 false z) else none, own := fun _ => none,
    took := fun _ => none, place := fun r => some (pl r) }

def top : Stated := .rel (.cmp .le (n "i") (lit 255))

#guard st.facts.isEmpty
#guard derives st (.holds .localInvariant 0 top none)
#guard !decideStated stSetting.toRelSetting (frameWith 300) top
-- The state does not describe the frame that holds 300, by the type of the
-- frame's root and of what its stores hold at the root's place, and
-- describes the one that holds 7, where the relation holds.
#guard !(modelsProblems st (frameWith 300) (vWith 300)).isEmpty
#guard (modelsProblems st (frameWith 7) (vWith 7)).isEmpty
#guard decideStated stSetting.toRelSetting (frameWith 7) top

end IllTypedFrame

/-! ## The statements that take `DerivesSound`: a referent outside its type's range

A referent is no root of the frame: it is what the frame's store holds at
the place a root's reference names, and `ModelsUnder` asked only that the
store holds there the content of the referent root's version, a version
with no cases whose content the valuation gives. The entry state of
`f(x: &u8)` with no requirement has no fact, a reference's type having no
range, so it described the frame whose root `x` holds a valid reference to
a place where the stores hold 300. The one derivation reads the
referent and derives `x^ <= 255` from the range of its type, and the
relation is false in that frame. It holds in the frame whose stores hold 7
there. `ModelsUnder` now asks what the frame's stores hold at each root's
place to be a value of the type of the root's version. -/

namespace IllTypedReferent

def sigR : EntrySig stSetting :=
  { fn := "f", params := ([("x", T.ref u8, true)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def st : St := stateAtEntry stSetting sigR

/-- The frame whose root `x` holds a valid reference to the place of `x^`,
between stores that hold `z` there, and the valuation that gives `entry x^`
that content. -/
def frameWith (z : Int) : RelFrame stSetting.toRelSetting :=
  { entry := storeOf [("x", .ref (pl "x^")), ("x^", .owned (.int 8 false z))],
    now := storeOf [("x", .ref (pl "x^")), ("x^", .owned (.int 8 false z))],
    history := ([rootOf "x"] : List Root), roots := [entryOf "x" (T.ref u8) (.ref (pl "x^"))] }
def vWith (z : Int) : SValuation :=
  { base := fun x => if x == "entry x^" then some (.int 8 false z) else none, own := fun _ => none,
    took := fun _ => none, place := fun r => some (pl r) }

def top : Stated := .rel (.cmp .le (.deref (n "x")) (lit 255))

#guard st.facts.isEmpty
#guard derives st (.holds .localInvariant 0 top none)
#guard !decideStated stSetting.toRelSetting (frameWith 300) top
-- The state does not describe the frame that holds 300, by the type of the
-- frame's root and of what its stores hold at the root's place, and
-- describes the one that holds 7, where the relation holds.
#guard !(modelsProblems st (frameWith 300) (vWith 300)).isEmpty
#guard (modelsProblems st (frameWith 7) (vWith 7)).isEmpty
#guard decideStated stSetting.toRelSetting (frameWith 7) top

end IllTypedReferent

/-! ## ExitDerivedGivesReturn: an entry store that holds no value of a parameter's type

`CoversUnder` asked of the activation's entry store only that it holds each
root's version at entry, and typed the store at the point alone. The body of
`f(x: u8)` writes 1 to `x`, and its postcondition `x <= 255` reads `x` at
entry. At an arrival at the exit whose entry store holds 300 at `x`, the
exit's state, which has not read `x` at entry, covers the arrival under the
valuation that gives `entry x` that content; the exit's view describes the
frame of the return, whose parameter holds 300; the one derivation
derives the postcondition in the view from the range of `x`'s type; and the
postcondition is false in that frame. Every premise of
`ExitDerivedGivesReturn` held there and its conclusion did not. `CoversUnder`
now types the content the entry store holds at each root with a version at
entry, and `ModelsUnder` the frame's store at entry likewise. -/

namespace IllTypedEntry

def post : Stated := .rel (.cmp .le (n "x") (lit 255))

def fSig : EntrySig stSetting :=
  { fn := "f", params := ([("x", u8, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [],
                  ensures := [{ route := none, body := post }] },
    ctx := {} }

def exitActs : List (Act stSetting) :=
  [.lit "one" (.int 8 false 1) u8, .write "x" [] (.value "one") "x1", .lit "ret" (u 5) u64]

def atExit : St := (stateAtEntry stSetting fSig).applyAll exitActs

/-- An arrival at the exit, `x` holding 1, whose entry store holds `z` at
`x`, and the valuation that gives `entry x` that content. -/
def aWith (z : Int) : ArrivalAt stSetting :=
  { arrive [("x", .owned (.int 8 false 1))] with entry := storeOf [("x", .owned (.int 8 false z))] }
def vWith (z : Int) : SValuation := witness (aWith z) [("entry x", .int 8 false z)] []

/-- The frame of the return: `x` as the entry store holds it, the result 5. -/
def retFrame (z : Int) : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "x" u8 (.owned (.int 8 false z))] (entryOf "result" u64 (o 5))
    (aWith z).entry (aWith z).store (aWith z).history

def owed : Obligation := .holds .postcondition 0 post none

#guard (stateAtEntry stSetting fSig).actsFormed exitActs && atExit.WellFormed
#guard derives (exitState fSig atExit "ret" owed) owed
#guard !decideStated stSetting.toRelSetting (retFrame 300) post
-- The exit's state does not cover the arrival whose entry store holds 300 at
-- `x`, and its view does not describe that frame of the return; with 7 the
-- state covers, the view describes and the postcondition holds.
#guard !covered atExit (aWith 300) (vWith 300)
#guard !(modelsProblems (exitView fSig atExit "ret") (retFrame 300) (viewValuation atExit (exitView fSig atExit "ret") (vWith 300))).isEmpty
#guard covered atExit (aWith 7) (vWith 7)
#guard (modelsProblems (exitView fSig atExit "ret") (retFrame 7) (viewValuation atExit (exitView fSig atExit "ret") (vWith 7))).isEmpty
#guard decideStated stSetting.toRelSetting (retFrame 7) post

end IllTypedEntry

/-! ## ExitDerivedGivesReturn: an entry of the frame of the return of another type than its value's

`ExitReturnFrame` names each parameter's entry of the frame of the return
and the result's, and gives each its content, and says nothing of their
types. `f(s: [u64])` requires `len(s) >= 3`, returns `s`'s value at entry,
and ensures `len(s) >= 3` and `len(result) >= 3`. Each is derived at the
exit in the exit's view, with the definedness of its read. In the frame of
the return whose entry of `s`, or of the result, has the type `Pair`,
holding the array `s` held, `len` has no value and that postcondition is
false; with the arrays' type both hold. Every other premise holds: the
exit's state covers the arrival under the valuation that keeps the
activation's entry, the contract has no route, and the exit admits every
variant. The exit's view does not describe the frame with either entry of
`Pair`, by that root's type. `ExitReturnFrame` now says that each
parameter's entry has the parameter's type and that the result's has the
type the returned value has in the state, with a content of it: false of
each entry of `Pair` here, true of the entries of the arrays' type. -/

namespace ExitEntryType

def lenAtLeast (x : String) : Stated := .rel (.cmp .ge (len (n x)) (lit 3))

def fSig : EntrySig stSetting :=
  { fn := "f", params := ([("s", T.arr u64, false)] : List (String × T × Bool)),
    contract := { params := ["s"], result := "result", requires := [lenAtLeast "s"],
                  ensures := [{ route := none, body := lenAtLeast "s" }, { route := none, body := lenAtLeast "result" }] },
    ctx := {} }

def atExit : St := (stateAtEntry stSetting fSig).applyAll [.read "ret" "s" []]

def held : Held := .owned (arrV [1, 2, 3])
def a : ArrivalAt stSetting := arrive [("s", held)]
def v : SValuation := witness a [("entry s", arrV [1, 2, 3])]

/-- The frame of the return, the entry of `s` and the result's of the types
given, each holding the array. -/
def retFrame (sTy rTy : T) : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "s" sTy held] (entryOf "result" rTy held) a.entry a.store a.history

def owed : List Obligation := owedAtExit fSig.contract { mayHold := none } false (fun _ => none)

#guard (stateAtEntry stSetting fSig).actsFormed [.read "ret" "s" []] && atExit.WellFormed
#guard covered atExit a v
#guard atExit.canon "ret" == "v entry s"
#guard owed.length == 4 && owed.all fun o => derives (exitState fSig atExit "ret" o) o
#guard !decideStated stSetting.toRelSetting (retFrame T.pair (T.arr u64)) (lenAtLeast "s")
#guard !decideStated stSetting.toRelSetting (retFrame (T.arr u64) T.pair) (lenAtLeast "result")
#guard [lenAtLeast "s", lenAtLeast "result"].all
  (decideStated stSetting.toRelSetting (retFrame (T.arr u64) (T.arr u64)))
#guard (modelsProblems (exitView fSig atExit "ret") (retFrame T.pair (T.arr u64)) (viewValuation atExit (exitView fSig atExit "ret") v)).any
  (·.startsWith "the root s")
#guard (modelsProblems (exitView fSig atExit "ret") (retFrame (T.arr u64) T.pair) (viewValuation atExit (exitView fSig atExit "ret") v)).any
  (·.startsWith "the root result")
#guard (modelsProblems (exitView fSig atExit "ret") (retFrame (T.arr u64) (T.arr u64)) (viewValuation atExit (exitView fSig atExit "ret") v)).isEmpty

/-- What `ExitReturnFrame` says of the entries' types, decided: each
parameter's entry has the parameter's type and a content of it, and the
result's the type the returned value has in the state and a content of it. -/
def entriesTyped (sTy rTy : T) : Bool :=
  fSig.params.all (fun p => stSetting.sameTy p.2.1 sTy) && typedHeld stSetting held sTy &&
    (atExit.tyOf (atExit.canon "ret")).any (stSetting.sameTy rTy) && typedHeld stSetting held rTy

#guard !entriesTyped T.pair (T.arr u64) && !entriesTyped (T.arr u64) T.pair
#guard entriesTyped (T.arr u64) (T.arr u64)

end ExitEntryType

/-! ## ExitDerivedGivesReturn: a parameter's entry whose content is no value of its type

`ExitReturnFrame` then asked of a parameter's entry only the parameter's
type, and of its content that the entry store holds it. The coverage of a
root types the entry store at an ordinary root, but of the referent of a
range parameter only the selected elements. Here the parameter `s` of type
`[u64]` is a root the state knows as such a referent: the range selects no
element, the entry store holds an aggregate with no part at `s`, and the
state covers the arrival. The frame of the return then holds that aggregate
at `s` as a `[u64]`, which it is not. `ModelsUnder` types a frame's roots
whatever the valuation, so the exit's view describes no such frame. A
derivation that derives every relation in a state is sound where the state
describes no frame, and `result <= 4` is false of the returned 5.
`ExitReturnFrame` now says that each parameter's content is a value of the
parameter's type, as it says of the result's. -/

namespace ExitParameterContent

def post : Stated := .rel (.cmp .le (n "result") (lit 4))

def fSig : EntrySig stSetting :=
  { fn := "f", params := ([("s", T.arr u64, false)] : List (String × T × Bool)),
    contract := { params := ["s"], result := "result", requires := [], ensures := [{ route := none, body := post }] },
    ctx := {} }

def range : FormalReads :=
  { parameter := "p", capture := "cap", mode := some .contiguous, params := [], byValue := [], result := "result",
    reads := [], writes := [], requirements := [], postconditions := [] }

def entered : St :=
  { nodes := [{ name := "entry p", kind := .ver (.value "cap"), ty := T.ref (T.arr u64) },
              { name := "cap", kind := .val .own, ty := T.ref (T.arr u64) },
              { name := "entry s", kind := .ver .base, ty := T.arr u64 }],
    roots := [("s", "entry s")], known := [("s", range)] }

def exitActs : List (Act stSetting) := [.lit "ret" (u 5) u64]
def atExit : St := entered.applyAll exitActs

/-- What the entry store holds at `s`: an aggregate with no part. -/
def empty : Owned := .agg false 0 .nil
def a : ArrivalAt stSetting := arrive [("s", .owned empty)]
def v : SValuation := witness a [("entry s", empty)] [("cap", .range (pl "s").run [])]

def retFrame : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "s" (T.arr u64) (.owned empty)] (entryOf "result" u64 (o 5)) a.entry a.store a.history

#guard entered.WellFormed && entered.actsFormed exitActs && atExit.WellFormed
#guard (atExit.formal? "s").isSome
#guard covered atExit a v
-- `EntryKept` holds: the version of `s` at entry has the entry store's content.
#guard sameHeld (a.entry.get? (pl "s")) (contentIn (evalAll stSetting v atExit) "entry s") &&
  (atExit.tyOf "entry s").any (stSetting.sameTy (T.arr u64))
#guard !decideStated stSetting.toRelSetting retFrame post
#guard modelsProblems (exitView fSig atExit "ret") retFrame (viewValuation atExit (exitView fSig atExit "ret") v) ==
  ["the root s holds no value of its type"]
-- What `ExitReturnFrame` now asks of the entry of `s` is false of it.
#guard !typedHeld stSetting (.owned empty) (T.arr u64)

end ExitParameterContent

/-! ## ExitDerivedGivesReturn: a root of the exit's view that a reference still selects

`State.unused` chose the roots of the exit's view apart from the roots the
state holds, and not from a root that left scope and that a value of the
state still selects. The root `exit result` holds 1, `k` holds a reference
to it, and it leaves scope. The state at the exit covers the arrival: `k`
holds that reference, whose place the arrival gives. The old view named its
result's root `exit result` again (`oldView`). With no place there, the
reference has no content and `k` disagrees with the store. With the place
the reference needs, the store has to hold the result there and holds
nothing. So the old view described no frame, and a sound derivation could
derive in it `result <= 4`, false of the returned 5. `exitView` and
`State.onRoute` now name each root apart from `State.nodeRoots` too. -/

namespace ExitViewRoot

open ExitParameterContent (post)

def fSig : EntrySig stSetting :=
  { fn := "f", params := ([] : List (String × T × Bool)),
    contract := { params := [], result := "result", requires := [], ensures := [{ route := none, body := post }] },
    ctx := {} }

def exitActs : List (Act stSetting) :=
  [.lit "one" (u 1) u64, .declare "t" "exit result" "one" "t0", .form "r" "exit result" [] (T.ref u64) none,
   .declare "k" "k" "r" "k0", .leave "exit result", .lit "ret" (u 5) u64]

def atExit : St := (stateAtEntry stSetting fSig).applyAll exitActs

def a : ArrivalAt stSetting := arrive [("k", .ref (pl "exit result"))]
def v : SValuation := witness a [] []

def retFrame : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [] (entryOf "result" u64 (o 5)) a.entry a.store a.history

/-- The exit's view as it was: its result's root apart from the state's roots alone. -/
def oldView : St :=
  let st := { atExit with names := [] }
  let root := st.unused "exit result"
  st.declare "result" root "ret" (st.unused "exit result version" [root])

#guard (stateAtEntry stSetting fSig).actsFormed exitActs && atExit.WellFormed
#guard covered atExit a v
#guard atExit.nodeRoots == ["exit result"] && (atExit.rootVer "exit result").isNone
#guard !decideStated stSetting.toRelSetting retFrame post
#guard oldView.names.lookup "result" == some "exit result"
#guard modelsProblems oldView retFrame (viewValuation atExit oldView v) == ["the store at the root k"]
#guard modelsProblems oldView retFrame v == ["the store at the root exit result"]
#guard (exitView fSig atExit "ret").names.lookup "result" == some "exit result'"
#guard (modelsProblems (exitView fSig atExit "ret") retFrame (viewValuation atExit (exitView fSig atExit "ret") v)).isEmpty

end ExitViewRoot

/-! ## REL-6 at a call: a root of the caller's view that a reference still selects

`callArgView` gives each nonliteral argument a binding with a root of its
own, and named that root apart from the roots the state holds alone, as the
exit's view did (`ExitViewRoot`). The root `call argument p` leaves scope
while `k` holds a reference to it, and the call passes 5 to `p`. The state at
the call covers the arrival, but the old view (`oldView`) gave the argument
that root again and described no frame in which `k` and the argument hold
what they hold. A sound derivation could derive in it the requirement
`p <= 4`, false of the argument. `callArgView` now names each root apart from
`State.nodeRoots` too. -/

namespace CallArgumentRoot

def info : CallInfo stSetting :=
  { callee := "g",
    contract := { params := ["p"], result := "result", requires := [.rel (.cmp .le (n "p") (lit 4))], ensures := [] },
    values := [("p", "arg")], result := "gr", resultTy := u64, site := "call g" }

def beforeActs : List (Act stSetting) :=
  [.lit "one" (u 1) u64, .declare "t" "call argument p" "one" "t0",
   .form "r" "call argument p" [] (T.ref u64) none, .declare "k" "k" "r" "k0", .leave "call argument p",
   .own "arg" u64]

def atCall : St := (stateAtEntry stSetting (sig [])).applyAll beforeActs

def a : ArrivalAt stSetting := arrive [("k", .ref (pl "call argument p"))]
def v : SValuation := witness a [] [("arg", o 5)]

/-- The frame a view of the call describes, its argument's binding named `x`. -/
def callFrame (x : String) : RelFrame stSetting.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := [entryOf x u64 (o 5), entryOf "k" (T.ref u64) (.ref (pl "call argument p"))] }

/-- The caller's view as it was: the argument's root apart from the state's names and roots alone. -/
def oldView : St :=
  let root := atCall.unused "call argument p" (atCall.names.map (·.1))
  atCall.declare root root "arg" (atCall.unused "call version p" [root])

def view : St := (callArgView atCall info).1

#guard (stateAtEntry stSetting (sig [])).actsFormed beforeActs && atCall.WellFormed
#guard covered atCall a v
#guard atCall.nodeRoots == ["call argument p"] && (atCall.rootVer "call argument p").isNone
#guard oldView.names.lookup "call argument p" == some "call argument p"
#guard modelsProblems oldView (callFrame "call argument p") (viewValuation atCall oldView v) ==
  ["the root k", "the store at the root k"]
#guard modelsProblems oldView (callFrame "call argument p") v == ["the store at the root call argument p"]
#guard view.names.lookup "call argument p'" == some "call argument p'"
#guard (modelsProblems view (callFrame "call argument p'") (viewValuation atCall view v)).isEmpty
-- The requirement the call owes in the view is false of the argument.
#guard (owedAtCall info.contract (callArgView atCall info).2).all fun
  | .holds _ _ s _ => !decideStated stSetting.toRelSetting (callFrame "call argument p'") s
  | _ => false

end CallArgumentRoot

/-! ## LocalInvariantHolds: an invariant over a name whose root holds no value

`State.localInvariant` reads its relation's names by `valuesFor`, which gives
each read its type's facts with no condition. `s` was consumed, so its root
holds no value at the arrival, which the state before the invariant covers.
The one derivation derives `s <= 2^64 - 1` there from the range of the
read's type, and after the invariant the read's type facts name a value
with no content. The read is of the consumption's version, which has no content under
any valuation, so no valuation covers the arrival. -/

namespace ConsumedInvariant

def entered : St := stateAtEntry stSetting (sig [("s", u64, false)])
def st : St := entered.applyAll [.write "s" [] .consumed "s1"]
def inv : LocalInvariant := { name := "bounded", rel := .cmp .le (n "s") (lit 18446744073709551615), certificate := none }
def after : St := st.localInvariant derives inv "bounded"

/-- An arrival whose store holds nothing at `s`, which held 3 at the
activation's entry. -/
def a : ArrivalAt stSetting := { arrive [] with entry := storeOf [("s", o 3)] }
def v : SValuation := witness a [("entry s", u 3)]

#guard entered.actsFormed [.write "s" [] .consumed "s1"] && st.WellFormed
#guard (owedAtInvariant inv).all (derives st)
#guard covered st a v
#guard after.has "v s1"
#guard !covered after a v
#guard (problems after a v).any (·.startsWith "the fact v s1:type")
-- `LocalInvariantHolds` takes that the invariant's reads hold values in the
-- point frame (`ReadsHeld`): false here, true where `s` holds 3.
#guard !frameReads stSetting (pointFrame stSetting st v a) (st.readsFor [.rel inv.rel])

def aKept : ArrivalAt stSetting := { arrive [("s", o 3)] with entry := storeOf [("s", o 3)] }
def vKept : SValuation := witness aKept [("entry s", u 3)]

#guard covered entered aKept vKept
#guard frameReads stSetting (pointFrame stSetting entered vKept aKept) (entered.readsFor [.rel inv.rel])
#guard covered (entered.localInvariant derives inv "bounded") aKept vKept

end ConsumedInvariant

/-! ## HeaderCoversEveryIteration: an invariant over a name whose root holds no value

The same at a loop's header, which reads its invariants' names by
`valuesFor` once the base batch is derived. `s` was consumed before the
loop; the entering state covers the arrival at the header in the first
iteration, the base batch is derived, and the header's state does not cover
it. The header writes nothing and has no summary and no counted binder, so
`BinderHolds` and `SummaryHolds` hold of every arrival. -/

namespace ConsumedHeader

open ConsumedInvariant (entered st a v aKept vKept)

def h : HeaderInfo :=
  { name := "L", writes := [], invariants := [.rel "bounded" (.cmp .le (n "s") (lit 18446744073709551615))] }

#guard h.formedIn st [] && (headerRejection derives h st []).isNone
#guard covered st a v
#guard !covered (header stSetting derives st h) a v
#guard (problems (header stSetting derives st h) a v).any (·.startsWith "the fact v s1:type")
-- `HeaderArrival.base` takes that the invariants' reads hold values in the
-- base batch's state (`ReadsHeld`): false here, true where `s` holds 3.
#guard !frameReads stSetting (pointFrame stSetting (baseBatchState st h) v a) ((baseBatchState st h).readsFor h.stated)
#guard frameReads stSetting (pointFrame stSetting (baseBatchState entered h) vKept aKept)
  ((baseBatchState entered h).readsFor h.stated)
#guard covered (header stSetting derives entered h) aKept vKept

end ConsumedHeader

/-! ## CallContinuationCovered: a reference argument whose referent holds no value

The referent of `x` was consumed before the call. The two versions
around `keep` coincide because it writes nothing. The old eager read of
that version demanded a type fact without content under any valuation.
There is no postcondition or carried invariant to justify this read.
The continuation can publish its result 0 without reading the referent. -/

namespace ConsumedReferent

def entered : St := stateAtEntry stSetting (sig [("x", T.ref u64, true)])
def beforeActs : List (Act stSetting) := [.write "x^" [] .consumed "x^1", .read "rx" "x" []]
def before : St := entered.applyAll beforeActs

def info : CallInfo stSetting :=
  { callee := "keep", contract := { params := ["p"], result := "result", requires := [], ensures := [] },
    ctx := { params := [("p", T.ref u64)] }, values := [], refs := [("p", "rx")], result := "kr", resultTy := u64, site := "call keep" }

def after : St := callContinuation stSetting before info

/-- An arrival whose store holds the reference at `x` and nothing at `x^`,
which held 3 at the activation's entry. -/
def a : ArrivalAt stSetting :=
  { arrive [("x", .ref (pl "x^"))] with entry := storeOf [("x", .ref (pl "x^")), ("x^", o 3)] }
def v : SValuation := witness a [("entry x^", u 3)]
def v' : SValuation := witness a [("entry x^", u 3)] [("kr", o 0)]

#guard entered.actsFormed beforeActs && before.WellFormed && info.formedIn before
#guard covered before a v
def eager := after.readVer "call keep p^ at the exit" "x^1" []
#guard eager.has "call keep p^ at the exit"
#guard !covered eager a v'
#guard (problems eager a v').any (·.startsWith "the fact call keep p^ at the exit:type")

/-- The former whole-target check at both ends of this call, whose
store is unchanged. -/
def referentHeld (st : St) (a : ArrivalAt stSetting) (v : SValuation) : Bool :=
  info.refs.all fun (_, r) =>
    ((st.singleTarget r).bind fun t => placeUnder stSetting st v t.root t.path).all fun q => (a.store.get? q).isSome

#guard !referentHeld before a v

/-- `x^` not consumed, holding 3. -/
def kept : St := entered.applyAll [.read "rx" "x" []]
def keptAfter : St := callContinuation stSetting kept info
def aKept : ArrivalAt stSetting :=
  { arrive [("x", .ref (pl "x^")), ("x^", o 3)] with entry := storeOf [("x", .ref (pl "x^")), ("x^", o 3)] }
def vKept : SValuation := witness aKept [("entry x^", u 3)]
def vKept' : SValuation := witness aKept [("entry x^", u 3)] [("kr", o 0)]

#guard info.formedIn kept && referentHeld kept aKept vKept
#guard covered kept aKept vKept && covered keptAfter aKept vKept'

-- There is no read in the callee's contract. Passing a reference
-- must not itself introduce a value for the caller's consumed place.
#guard !after.has "call keep p^ at the exit" && covered after a v'

end ConsumedReferent

/-! ## EdgeActsCovered: a counted binder's edge over a name whose root holds no value

A counted binder's edge reads the binder and the upper endpoint by
`valuesFor`, which gives each read its type's facts with no condition. `n`
was consumed, so its root holds no value. On the edge that leaves the loop,
`i >= n`, the facts the edge adds hold in the frame of the state's values,
the read of `n` being bound to its type's least value, and the state before
covers the arrival; after the edge the read's type fact names a value with
no content. `ActTaken` now takes that the edge's reads hold values
(`HeldAt`): false here, true where `n` holds 5. -/

namespace ConsumedBinder

def entered : St := stateAtEntry stSetting (sig [("i", u64, false), ("n", u64, false)])
def st : St := entered.applyAll [.write "n" [] .consumed "n1"]
def edge : Act stSetting := .binder "i" "n" false "edge"

/-- An arrival whose store holds 9 at `i` and nothing at `n`, which held 5 at
the activation's entry. -/
def a : ArrivalAt stSetting := { arrive [("i", o 9)] with entry := storeOf [("i", o 9), ("n", o 5)] }
def v : SValuation := witness a [("entry i", u 9), ("entry n", u 5)]

/-- The facts an act adds hold in the frame of the values of the state it
leaves, as `ActTaken` asks of an edge. -/
def addedHold (st : St) (act : Act stSetting) (a : ArrivalAt stSetting) (v : SValuation) : Bool :=
  let st' := st.perform act
  (st'.facts.filter fun f => st.facts.all (·.id != f.id)).all fun f =>
    decideStated stSetting.toRelSetting (frameOf stSetting st' (evalAll stSetting v st') a.entry a.store a.history)
      f.stated

#guard entered.actsFormed [.write "n" [] .consumed "n1"] && st.WellFormed && edge.formedIn st
#guard covered st a v
#guard addedHold st edge a v
#guard !heldAt stSetting st a ["i", "n"]
#guard !covered (st.perform edge) a v
#guard (problems (st.perform edge) a v).any (·.endsWith "names a value with no content")

/-- `n` not consumed, holding 5. -/
def aKept : ArrivalAt stSetting := { a with store := storeOf [("i", o 9), ("n", o 5)] }

#guard edge.formedIn entered && covered entered aKept v && addedHold entered edge aKept v
#guard heldAt stSetting entered aKept ["i", "n"]
#guard covered (entered.perform edge) aKept v

end ConsumedBinder

/-! ## ExitDerivedGivesReturn: a postcondition over a referent the body consumed

The body of `f(x: &u64)` consumes `x^`, and the postcondition `x^ <= 2^64 - 1`
reads it. The exit's state covers the arrival, whose store holds nothing at
`x^`; the one derivation derives the postcondition in the exit's view
from the range of the referent's type; and in the frame of the return the
read of `x^` reaches no value, so the postcondition has no truth value.
`ExitDerivedGivesReturn` now takes that each owed obligation's reads of
roots reach what the frame of the return holds (`frameReads`): false here,
true where `x^` holds 3, where the postcondition holds. -/

namespace ConsumedAtExit

def post : Stated := .rel (.cmp .le (.deref (n "x")) (lit 18446744073709551615))

def fSig : EntrySig stSetting :=
  { fn := "f", params := ([("x", T.ref u64, true)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [],
                  ensures := [{ route := none, body := post }] },
    ctx := {} }

def exitActs : List (Act stSetting) := [.write "x^" [] .consumed "x^1", .lit "ret" (u 5) u64]

def atExit : St := (stateAtEntry stSetting fSig).applyAll exitActs

def a : ArrivalAt stSetting :=
  { arrive [("x", .ref (pl "x^"))] with entry := storeOf [("x", .ref (pl "x^")), ("x^", o 3)],
                                        history := [rootOf "x"] }
def v : SValuation := witness a [("entry x^", u 3)]

/-- The frame of the return over an arrival's stores. -/
def retFrame (b : ArrivalAt stSetting) : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "x" (T.ref u64) (.ref (pl "x^"))] (entryOf "result" u64 (o 5)) b.entry b.store
    b.history

def owed : Obligation := .holds .postcondition 0 post none

#guard (stateAtEntry stSetting fSig).actsFormed exitActs && atExit.WellFormed
#guard covered atExit a v
#guard derives (exitState fSig atExit "ret" owed) owed
#guard !decideStated stSetting.toRelSetting (retFrame a) post
#guard !frameReads stSetting (retFrame a) owed.rootReads

/-- `x^` not consumed, holding 3. -/
def keptActs : List (Act stSetting) := [.lit "ret" (u 5) u64]
def kept : St := (stateAtEntry stSetting fSig).applyAll keptActs
def aKept : ArrivalAt stSetting := { a with store := storeOf [("x", .ref (pl "x^")), ("x^", o 3)] }

#guard (stateAtEntry stSetting fSig).actsFormed keptActs && kept.WellFormed
#guard covered kept aKept v
#guard derives (exitState fSig kept "ret" owed) owed
#guard frameReads stSetting (retFrame aKept) owed.rootReads
#guard decideStated stSetting.toRelSetting (retFrame aKept) post

end ConsumedAtExit

/-! ## ExitDerivedGivesReturn: right result type, wrong content

The returned value's node has the array type in both instances. The
postcondition reads its length on both sides of a comparison. The derivation
derives both definedness and the comparison, but an integer held in that
node has no length. There is no root at the exit where the state's store
typing could exclude that integer. The result entry's own typing does. -/

namespace ExitResultContent

def post : Stated := .rel (.cmp .le (len (n "result")) (len (n "result")))
def fSig : EntrySig stSetting :=
  { fn := "f", params := [], ctx := {},
    contract := { params := [], result := "result", requires := [], ensures := [{ route := none, body := post }] } }
def atExit : St := (stateAtEntry stSetting fSig).addValue "ret" .own (T.arr u64)
def a : ArrivalAt stSetting := arrive []
def v (h : Held) : SValuation := witness a [] [("ret", h)]
def retFrame (h : Held) : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [] (entryOf "result" (T.arr u64) h) a.entry a.store a.history
def owed := owedAtExit fSig.contract { mayHold := none } false (fun _ => none)
def good : Held := .owned (arrV [7])

#guard atExit.WellFormed && (atExit.tyOf "ret").any (stSetting.sameTy (T.arr u64))
#guard !owed.isEmpty && owed.all fun o => derives (exitState fSig atExit "ret" o) o
#guard covered atExit a (v (o 7)) && covered atExit a (v good)
#guard sameHeld (contentIn (evalAll stSetting (v (o 7)) atExit) "ret") (some (o 7))
#guard owed.all fun goal => frameReads stSetting (retFrame (o 7)) goal.rootReads
#guard !typedHeld stSetting (o 7) (T.arr u64) && typedHeld stSetting good (T.arr u64)
#guard (modelsProblems (exitView fSig atExit "ret") (retFrame (o 7)) (viewValuation atExit (exitView fSig atExit "ret") (v (o 7)))) ==
  ["the root result holds no value of its type"]
#guard (modelsProblems (exitView fSig atExit "ret") (retFrame good) (viewValuation atExit (exitView fSig atExit "ret") (v good))).isEmpty
#guard !decideStated stSetting.toRelSetting (retFrame (o 7)) post
#guard decideStated stSetting.toRelSetting (retFrame good) post

end ExitResultContent

/-! ## HeaderCoversEveryIteration: the upper endpoint has been consumed

There are no written invariants. Reading the endpoints still introduces
the upper endpoint's type facts, even without a derived upper bound. The
lower endpoint and the binder hold 5 both times. -/

namespace ConsumedEndpoint

open Binder (entering h base a0)
def st : Cx := entering.applyAll [.write "hi" [] .consumed "hi1"]
def a : ArrivalAt cx := { a0 with store := storeOf [("lo", o 5), ("i", o 5)] }
def v : SValuation := val a base [("L i value", o 5)]

#guard st.WellFormed && h.formedIn st [] && (headerRejection never h st []).isNone
#guard covers st a v && !covers (header cx never st h) a v
#guard (probs (header cx never st h) a v).any (·.startsWith "the fact v hi1:type")
#guard !frameReads cx (pointFrame cx st v a) (st.valueReads h.endpoints)
#guard frameReads cx (pointFrame cx entering v a0) (entering.valueReads h.endpoints)
#guard covers entering a0 v && covers (header cx never entering h) a0 v

end ConsumedEndpoint

/-! ## HeaderCoversEveryIteration: a next-header input has consumed an invariant's root

The base batch reads `s` before the body consumes it. The next batch is
derived too, but its input no longer holds a value at `s`. A header version
taken from that store has no content to give the invariant's read. -/

namespace ConsumedNext

open ConsumedInvariant (entered st a v aKept vKept)
def h : HeaderInfo := { ConsumedHeader.h with writes := [("s", { path := [] })] }
def hdr := header stSetting derives entered h
def kept := witness aKept [("entry s", u 3)] [("L s", o 3)]

#guard h.formedIn entered [st] && (headerRejection derives h entered [st]).isNone
#guard covered entered aKept vKept && covered hdr aKept kept
#guard covered st a v && !covered hdr a v
#guard (problems hdr a v).any (·.endsWith "names a value with no content")
#guard !frameReads stSetting (pointFrame stSetting (nextBatchState st h) v a)
  ((nextBatchState st h).readsFor h.stated)
#guard frameReads stSetting (pointFrame stSetting (nextBatchState entered h) vKept aKept)
  ((nextBatchState entered h).readsFor h.stated)

end ConsumedNext

/-! ## A reference's validity follows the actual binding

The reference parameter named `p` is stored at `slot`. Its referent has a
value in both frames. Only a history validating the actual root lets the
point frame read that referent. -/

namespace ReferenceRoot

def st := stateAtEntry stSetting (sig [("p", T.ref u64, true)])
def a : ArrivalAt stSetting :=
  { arrive [("slot", .ref (pl "obj")), ("obj", o 3)] [] [("p", "slot"), ("p^", "obj")] with
    history := [rootOf "slot"] }
def v := witness a [("entry p^", u 3)]
def wrong : ArrivalAt stSetting := { a with history := [rootOf "p"] }
def clause : Stated := .rel (.cmp .le (deref "p") (lit 5))

#guard covered st a v && covered st wrong v && heldAt stSetting st a ["p"]
#guard (readAt stSetting.toRelSetting (pointFrame stSetting st v a) false (deref "p")).isSome
#guard (readAt stSetting.toRelSetting (pointFrame stSetting st v wrong) false (deref "p")).isNone
#guard frameReads stSetting (pointFrame stSetting st v a) (st.readsFor [clause])
#guard !frameReads stSetting (pointFrame stSetting st v wrong) (st.readsFor [clause])

end ReferenceRoot

/-! ## A clause that reads a reference's referent only at the entry

`p`'s referent was consumed after the entry, so the store holds nothing
there now. The clause reads `p^` at the entry alone, and `valuesFor` with
that request makes no read of the referent's present version. So what
`valuesFor` reads of `p` holds a value where `p` does, and the clause's own
reads (`Stated.rootReads`) name the referent only at the entry. -/

namespace EntryReferent

def entered := stateAtEntry stSetting (sig [("p", T.ref u64, true)])
def st := entered.applyAll [.write "p^" [] .consumed "gone"]
def a : ArrivalAt stSetting :=
  { ReferenceRoot.a with store := storeOf [("slot", .ref (pl "obj"))] }
def v := witness a [("entry p^", u 3)]
def atEntry : Stated := .rel (.cmp .le (.entry (deref "p")) (lit 5))
def nowToo : Stated := .rel (.cmp .le (deref "p") (lit 5))
def after := st.valuesFor ["p"] (fun r => if r == "p^" then some "entry p^" else none) (some atEntry.readUses)

#guard entered.actsFormed [.write "p^" [] .consumed "gone"] && st.WellFormed && covered st a v
#guard (a.store.get? (pl "obj")).isNone && atEntry.names == ["p"] && nowToo.names == ["p"]
#guard heldAt stSetting st a ["p"]
#guard frameReads stSetting (pointFrame stSetting st v a) (st.readsFor [atEntry])
#guard (after.2.entryDeref "p").isSome && (after.2.deref "p").isNone && covered after.1 a v
-- A clause that reads the referent now is still refused by its own reads.
#guard !frameReads stSetting (pointFrame stSetting st v a) (st.readsFor [nowToo])

end EntryReferent

/-! ## A consumed name and a constant with the same spelling

The point frame lacks a root for the consumed binding. L7 then reads the
folded constant `N`, while `valuesFor` still reads the consumed binding. -/

namespace ShadowedConstant

def entered := stateAtEntry stSetting (sig [("N", u64, false)])
def st := entered.applyAll [.write "N" [] .consumed "moved"]
def a : ArrivalAt stSetting := { arrive [] with entry := storeOf [("N", o 3)] }
def v := witness a [("entry N", u 3)]
def inv : LocalInvariant :=
  { name := "bounded", rel := .cmp .le (n "N") (lit 18446744073709551615), certificate := none }

#guard st.WellFormed && covered st a v
#guard frameReads stSetting (pointFrame stSetting st v a) (st.readsFor [.rel inv.rel])
#guard !heldAt stSetting st a ["N"]
-- The one derivation refuses a read of a name that a constant has too. Under
-- one that does not, the invariant's fact names a value with no content.
#guard !(owedAtInvariant inv).any (derives st)
#guard (problems (st.localInvariant (fun _ _ => true) inv "bounded") a v).any (·.endsWith "names a value with no content")

def kept : ArrivalAt stSetting := { a with store := a.entry }
#guard covered entered kept v && heldAt stSetting entered kept ["N"]
#guard covered (entered.localInvariant derives inv "bounded") kept v

-- A constant in the same clause is harmless when it names no binding.
def separate (s : St) (xs : List String) : Bool := s.bindingsApart xs
def plain := stateAtEntry stSetting (sig [("i", u64, false)])
def good := arrive [("i", o 3)]
def vg := witness good [("entry i", u 3)]
#guard !separate st ["N"] && separate plain ["i", "N"]
#guard covered plain good vg && heldAt stSetting plain good ["i", "N"]
#guard frameReads stSetting (pointFrame stSetting plain vg good) (plain.valueReads ["i", "N"])

def loop : HeaderInfo := { name := "bounds", writes := [], invariants := [.rel "bounded" inv.rel] }
#guard !loop.formedIn entered [] && loop.formedIn plain [plain]
#guard !(baseBatchState entered loop).bindingsApart ["N"]
#guard !(nextBatchState entered loop).bindingsApart ["N"]
#guard (headerValues stSetting derives plain loop).bindingsApart ["N"]

end ShadowedConstant

/-! ## The frame of a routed postcondition

The postcondition of `OnRoute` reads two payload binders. The result and
parameter entries alone provide neither. The frame extended by the
selected route provides both, as does the state for that obligation. -/

namespace RouteReads

open StateProbe.OnRoute (rBody rSig onBranch frame v)
def ret := entryOf "result" T.insn (.owned (branch 4 6))
def bare := returnFrame stSetting [] ret (storeOf []) (storeOf []) []
def owed := owedAtExit rSig.contract { mayHold := some [1] } false (fun _ => some 1)

#guard owed.any fun goal => !frameReads stSetting bare goal.rootReads
#guard !(modelsProblems onBranch bare v).isEmpty
#guard owed.all fun goal => frameReads stSetting (frame (branch 4 6) 4 6) goal.rootReads
#guard (modelsProblems onBranch (frame (branch 4 6) 4 6) v).isEmpty
#guard decideStated stSetting.toRelSetting (frame (branch 4 6) 4 6) rBody

-- The concrete route guards the field construction, even if either
-- variant is possible statically. An absent field and a wrong field type
-- each prevent construction for a selected return.
def both := owedAtExit rSig.contract { mayHold := some [0, 1] } false (fun _ => some 1)
def returning (w : Owned) := returnFrame stSetting [] { ret with held := .owned w } (storeOf []) (storeOf []) []
def readsAll (w : Owned) := both.all (exitReads stSetting rSig.contract (returning w))
#guard both.length == 1 && readsAll (branch 4 6) && readsAll (jump 4)
#guard !readsAll (.agg false 1 (Parts.ofList [some (u 4)]))
#guard !readsAll (.agg false 1 (Parts.ofList [some (u 4), some (Owned.bool true)]))
#guard (payloadFrame stSetting bare "result" StateProbe.OnRoute.rRoute).any fun g =>
  decideStated stSetting.toRelSetting g rBody &&
  decideStated stSetting.toRelSetting bare
    ((Ensures.mk (some StateProbe.OnRoute.rRoute) rBody).atResult "result").1
#guard (owedAtExit rSig.contract (.propagated 0) false (fun _ => some 1)).isEmpty
#guard (owedAtExit rSig.contract (.propagated 1) false (fun _ => some 1)).length == 1

-- A route can bind a name absent from the contract's context but present
-- in the setting's constant table. Even an unused binder prevents reading
-- the selected clause, though the exit derives it (#2189).
namespace RouteConstant

def clause : Stated := .rel (.cmp .le (lit 0) (lit 1))
def call (x : String) : CallInfo stSetting :=
  let rt : Route := { result := none, variant := "Branch", binds := [{ field := "t", bound := x }] }
  { callee := "f", values := [], result := "ret", resultTy := T.insn, site := "",
    contract := { rSig.contract with ensures := [{ route := some rt, body := clause }] } }
def goal : Obligation := .routed 0 1 clause
def proved (x : String) : Bool :=
  let sig := { rSig with contract := (call x).contract }
  (call x).clausesFormed && ObligationProblem.derives (exitState sig StateProbe.OnRoute.atExit "ret" goal) goal
def reads (x : String) := exitReads stSetting (call x).contract bare goal

#guard proved "bt" && reads "bt"
#guard proved "N" && !reads "N"
#guard !{ call "N" with ctx := { consts := ["N"] } }.clausesFormed

end RouteConstant

end RouteReads

/-! ## The type of a parameter's entry version at an exit

The result and parameter entries agree with the signature. The state has
the right entry content for `s`, but gives the entry version the array type
while the signature gives the parameter the record type. Comparing contents alone misses the mismatch. The state and its view still derive both length bounds
from the array requirement, while the frame cannot read the first length. -/

namespace ExitVersionType

open ExitEntryType (atExit fSig held a v retFrame owed lenAtLeast)
def other : EntrySig stSetting := { fSig with params := [("s", T.pair, false)] }
def tyMatches (s : EntrySig stSetting) : Bool :=
  s.params.all fun p => (atExit.tyOf (entryVerName p.1)).any (stSetting.sameTy p.2.1)

#guard covered atExit a v && sameHeld (a.entry.get? (pl "s")) (contentIn (evalAll stSetting v atExit) "entry s")
#guard !tyMatches other && tyMatches fSig
#guard typedHeld stSetting held T.pair && typedHeld stSetting held (T.arr u64)
#guard owed.all fun goal => derives (exitState other atExit "ret" goal) goal &&
  frameReads stSetting (retFrame T.pair (T.arr u64)) goal.rootReads
#guard !decideStated stSetting.toRelSetting (retFrame T.pair (T.arr u64)) (lenAtLeast "s")
#guard (modelsProblems (exitView other atExit "ret") (retFrame T.pair (T.arr u64)) (viewValuation atExit (exitView other atExit "ret") v)).any
  (·.startsWith "the root s")

def kept (s : EntrySig stSetting) (st : St) : Bool :=
  s.params.all fun (x, ty, _) =>
    (st.rootVer x).isSome && st.isVer (entryVerName x) &&
    (st.tyOf (entryVerName x)).any (stSetting.sameTy ty) &&
    (a.place x).any fun p => sameHeld (a.entry.get? p) (contentIn (evalAll stSetting v st) (entryVerName x))
#guard kept fSig atExit && !kept other atExit
#guard !kept fSig { atExit with roots := [] }
#guard !kept fSig { atExit with nodes := atExit.nodes.filter (·.name != entryVerName "s") }

end ExitVersionType

/-! ## The two laws for type facts in the frame of values

The lower endpoint cannot witness an empty interval. For an enum, a tag
below the number of variants need not satisfy any of the type's variant
atoms if two names coincide. Each atom tests its name's first index. -/

namespace TypeFactLaws

def ordered (hi : Int) : StateSetting := { stSetting with range := fun _ => some (1, hi) }

def lowerFits (hi : Int) : Bool :=
  (defaultHeld (ordered hi) u64).any fun h => inTypeRange (ordered hi) h u64

#guard !decide ((1 : Int) ≤ 0) && !lowerFits 0
#guard decide ((1 : Int) ≤ 1) && lowerFits 1

def named (second : String) : StateSetting :=
  { stSetting with toRelSetting := { RelProbe.setting with variants := fun _ => some ["A", second] } }

def secondHolds (second : String) : Bool × Bool :=
  let σ := named second
  let h := Held.owned (branch 4 6)
  let st := ({} : State σ).addValue "v1" .own T.insn
  let v := witness (arrive []) [] [("v1", h)]
  let f := frameOf σ st (evalAll σ v st) (storeOf []) (storeOf []) []
  (st.WellFormed && inTypeRange σ h T.insn && !st.facts.isEmpty,
    st.facts.all fun fact => decideStated σ.toRelSetting f fact.stated)

#guard !noRepeat ["A", "A"] && secondHolds "A" == (true, false)
#guard noRepeat ["A", "B"] && secondHolds "B" == (true, true)

end TypeFactLaws

/-! ## A name map does not account for an unmapped referent

The two frames have the same stores and history. The mapped name has
the same type and reference in both, but only one root is valid. With
no referent mapping the raw substitution retains the selection.
The checked rewrite rejects it. -/

namespace UnmappedReferent

def frameAt (r : String) : RelFrame cx.toRelSetting :=
  let s := storeOf [("obj", o 3)]
  { entry := s, now := s, history := [rootOf "p"],
    roots := [{ name := "p", root := rootOf r, held := .ref (pl "obj"), ty := T.ref u64 }] }

def m : ReadMap := { name := fun x => if x == "p" then some "p" else none }
def clause : Stated := .rel (.cmp .eq (deref "p") (lit 3))

#guard clause.names == ["p"] && (clause.toValues m).names == ["p"]
#guard m.name "p" == some "p" && (m.deref "p").isNone
#guard decideStated cx.toRelSetting (frameAt "p") clause
#guard !decideStated cx.toRelSetting (frameAt "slot") (clause.toValues m)
#guard decideStated cx.toRelSetting (frameAt "p") (clause.toValues m)

-- A value named p does not discharge the missing selection of p.
def pState : Cx := ({} : Cx).addValue "p" .own (T.ref u64)
#guard !(pState.addRead "unresolved" [] (clause.toValues m) .entry).facts.any (·.source == .entry)

end UnmappedReferent

/-! ## A range binder captures the mapped name

The map sends the free name `x` to a value with the same type and content.
The mapped value must remain free even when the range binds `i` to 0. -/

namespace CapturedName

def frameFor (x : String) : RelFrame cx.toRelSetting :=
  { entry := storeOf [], now := storeOf [], history := [], roots := [entryOf x u64 (o 3)] }

def renameTo (y : String) : ReadMap := { name := fun x => if x == "x" then some y else none }
def clause : Stated :=
  .range { name := "fixed", binders := [{ var := "i", lo := lit 0, hi := lit 1 }],
           guards := [], concl := [.cmp .eq (n "x") (lit 3)] }

#guard clause.names == ["x"] && (clause.toValues (renameTo "i")).names == ["i"]
#guard decideStated cx.toRelSetting (frameFor "x") clause
#guard decideStated cx.toRelSetting (frameFor "i") (clause.toValues (renameTo "i"))
#guard decideStated cx.toRelSetting (frameFor "j") (clause.toValues (renameTo "j"))

-- The lower endpoint of j reads the earlier binder. Its upper endpoint
-- reads the selection, whose replacement has that same spelling.
def sel : ReadMap := { deref := fun x => if x == "p" then some "i" else none }
def later : Stated :=
  .range { name := "later",
           binders := [{ var := "i", lo := lit 0, hi := lit 1 },
                       { var := "j", lo := n "i", hi := .add (deref "p") (lit 1) }],
           guards := [], concl := [.cmp .eq (deref "p") (lit 3), .cmp .eq (n "i") (lit 0)] }
#guard decideStated cx.toRelSetting (UnmappedReferent.frameAt "p") later
#guard (later.toValues sel).names.contains "i"
#guard decideStated cx.toRelSetting (frameFor "i") (later.toValues sel)

#guard (later.checkedValues cx sel).isSome
#guard (UnmappedReferent.clause.checkedValues cx UnmappedReferent.m).isNone
#guard (UnmappedReferent.clause.checkedValues cx sel).isSome

-- Only the second occurrence needs the base itself.
def both : Stated := .rel (.cmp .eq (deref "p") (n "p"))
#guard (both.checkedValues cx sel).isNone
#guard (both.checkedValues cx { sel with name := UnmappedReferent.m.name }).isSome

end CapturedName

/-! ## A reference parameter with a typed referent but no valid reference

The entry requirement only asks for equality where the selection is
defined. In the frame with empty history it holds vacuously. The entry
state reads the referent directly, so it asserts the equality of 3 and 0.
The same frame with a valid reference rejects the requirement. -/

namespace EntryValidity

def req : Stated :=
  .range { name := "zero", binders := [{ var := "i", lo := lit 0, hi := lit 1 }],
           guards := [], concl := [.cmp .eq (deref "p") (lit 0)] }
def fSig := sigOf [("p", T.ref u64, true)] [req]
def a := arriveCx [("p", .ref (pl "p^")), ("p^", o 3)]
def valid : ArrivalAt cx := { a with history := [rootOf "p"] }
def v := val a [("entry p^", u 3)]

#guard !cx.refValid a.history (rootOf "p") && cx.refValid valid.history (rootOf "p")
#guard covers (entryRoots cx fSig) a v && covers (entryRoots cx fSig) valid v
#guard decideStated cx.toRelSetting (entryFrame cx fSig a) req
#guard !decideStated cx.toRelSetting (entryFrame cx fSig valid) req
#guard factBad (stateAtEntry cx fSig) a v

def zero : ArrivalAt cx := { arriveCx [("p", .ref (pl "p^")), ("p^", o 0)] with history := valid.history }
#guard decideStated cx.toRelSetting (entryFrame cx fSig zero) req
#guard covers (stateAtEntry cx fSig) zero (val zero [("entry p^", u 0)])

end EntryValidity

/-! ## Facts retained across a call

The call has no arguments, writes, requirements or posts. It returns 0
with the same store and a history in which no reference is valid.
No choice of the old value of p can make a dereference valid there. -/

namespace RetainedRead

def info : CallInfo cx :=
  { callee := "unitCall", contract := { params := [], result := "out", requires := [], ensures := [] },
    values := [], result := "ret", resultTy := u64, site := "call" }
def a : ArrivalAt cx := { arriveCx [("obj", o 3)] with history := [rootOf "p"] }
def returned : ArrivalAt cx := { a with history := [] }
def v := val a [("obj0", u 3)] [("p", .ref (pl "obj")), ("ret", o 0)]
def st : Cx := (({} : Cx).addValue "p" .own (T.ref u64)).addFact "old" [] UnmappedReferent.clause .entry
def selected : Cx :=
  let s := (({} : Cx).addNode "obj0" (.ver .base) u64).readVer "selected" "obj0" []
  s.addFact "old" [] (.rel (.cmp .eq (n "selected") (lit 3))) .entry

#guard !st.WellFormed
#guard info.formedIn st && (callWrites cx info).isEmpty
#guard cx.typed (u 0) u64 && covers st a v && covers (callContinuation cx st info) a v
#guard factBad (callContinuation cx st info) returned v
#guard selected.WellFormed && covers selected a v && covers (callContinuation cx selected info) returned v

-- The extent at formation must survive a subsequent change in history.
def xs := arrV [3]
def prior : ArrivalAt cx := { arriveCx [("xs", .owned xs)] with history := [rootOf "r"] }
def base : Cx := ({} : Cx).applyAll [.lit "arr" xs (T.arr u64), .declare "xs" "xs" "arr" "xs0"]
def form (k : Int) : Act cx := .form "r" "xs" [] (T.ref (T.arr u64)) (some (lit k))
def formedRef := base.perform (form 1)
def w := val prior [] [("ret", o 0)]

#guard (form 1).formedIn base && formedRef.WellFormed && covers formedRef prior w
#guard info.formedIn formedRef && formedRef.facts.any (·.source == .formation)
#guard covers (callContinuation cx formedRef info) { prior with history := [] } w
-- A typed reference alone supplies no equality with the extent.
#guard (form 2).formedIn base && factBad (base.perform (form 2)) prior w

#guard extentAt cx base w prior "xs" [] (T.ref (T.arr u64)) (some (lit 1))
#guard !extentAt cx base w prior "xs" [] (T.ref (T.arr u64)) (some (lit 2))

def live := len (deref "r")
#guard !(.arm "arr" [.literal live] 0 "arm" : Act cx).formedIn formedRef
#guard !(.form "other" "xs" [] (T.ref (T.arr u64)) (some live) : Act cx).formedIn formedRef
#guard !(selected.addFact "live" [] (.rel (.unchanged (n "selected"))) .entry).WellFormed
#guard
  let clean : Cx := { st with facts := [] }
  let test := Rel.cmp .eq (.add (lit 1) (deref "p")) (lit 4)
  !(clean.addFact "nested" [] (.rel (.truth2 .band test test)) .entry).WellFormed

-- A constant selection need not contain a dereference.
def table : Cx := ({} : Cx).addFact "first" [] (.rel (.cmp .eq (.index (n "TABLE") (lit 0)) (lit 10))) .entry
def withTable (k : Int) : Store := { roots := [(.constant "TABLE", .owned (arrV [k]))] }
def src : ArrivalAt cx := { arriveCx [] with entry := withTable 10, store := withTable 10 }

#guard table.WellFormed && covers table src (val src [])
#guard factBad table { src with store := withTable 11 } (val src [])
#guard !constantsKept cx.toRelSetting src.store (withTable 11)
#guard !constantsKept cx.toRelSetting src.store (storeOf [])
#guard !constantsKept cx.toRelSetting (storeOf []) src.store

def unrelated := { src.store with roots := (rootOf "other", o 9) :: src.store.roots }
#guard constantsKept cx.toRelSetting src.store unrelated
#guard covers table { src with store := unrelated } (val src [])

end RetainedRead

/-! ## A route selects the entire range, including its upper bound

The Branch route binds bt. With Jump the source implication holds and
the Branch field does not exist. With Branch the bound exists and the
conclusion distinguishes publication from omitting the clause. -/

namespace RoutedBound

def body (z : Int) : Stated :=
  .range { name := "targets", binders := [{ var := "i", lo := lit 0, hi := n "bt" }],
           guards := [], concl := [.cmp .lt (n "i") (lit z)] }
def post (z : Int) : Ensures := { route := some OnRoute.rRoute, body := body z }
def ctx : PlaceCtx cx.toRelSetting := { results := [("result", T.insn)] }
def info (z : Int) : CallInfo cx :=
  { RoutedElsewhere.info with contract := { RoutedElsewhere.info.contract with ensures := [post z] } }
def after (z : Int) : Cx := callContinuation cx {} (info z)
def v (ret : Owned) := val RoutedElsewhere.a [] [("c", .owned ret)]
def selected := OnRoute.frame (branch 4 6) 4 6

#guard (routeFailure cx.toRelSetting ctx OnRoute.rRoute).isNone
#guard (statedFailure cx.toRelSetting (routedCtx cx.toRelSetting ctx OnRoute.rRoute) .postcondition (body 4)).isNone
#guard (info 4).formedIn {} && (after 4).WellFormed && (after 4).facts.any (·.source == .call)
#guard evalRel cx.toRelSetting RoutedElsewhere.frame (.isV (n "result") false "Branch") == some false
#guard !decideStated cx.toRelSetting RoutedElsewhere.frame ((post 4).atResult "result").1
#guard covers (after 4) RoutedElsewhere.a (v (jump 4))
#guard decideStated cx.toRelSetting selected (body 4) && covers (after 4) RoutedElsewhere.a (v (branch 4 6))
#guard !decideStated cx.toRelSetting selected (body 3) && factBad (after 3) RoutedElsewhere.a (v (branch 4 6))

def joined (z : Int) : Cx := join cx "J" {} [after z, {}]
def atJoin (k : Nat) (z : Int) (ret : Owned) : Bool :=
  let a := arriveCx [] [("J", k)]
  covers (joined z) a (val a [] [("c", .owned ret)])

#guard (joined 4).facts.any (·.source == .call)
#guard atJoin 0 4 (jump 4)
#guard atJoin 0 4 (branch 4 6) && !atJoin 0 3 (branch 4 6) && atJoin 1 3 (branch 4 6)

#guard !((after 4).facts.any fun f => f.source == .call && f.plain)
#guard !((joined 4).facts.any fun f => f.source == .call && f.plain)

end RoutedBound

/-! ## MSR-3 compares a float's bits at two versions

This setting interprets the probes' pair tag as a fieldless float type
without equality. A call writes the entire referent. The two versions of the
referent are fixed by the literal before it and the store afterwards. -/

namespace UnchangedBits

def scalar := T.pair
def allowsEquality (ty : T) : Bool := ty != scalar && tEquality ty
def rel : RelSetting :=
  { RelProbe.setting with
    field := fun _ _ => none
    carries := fun _ => []
    isEquality := allowsEquality }
def typed : Owned → T → Bool
  | .float 32 b, .pair => decide (b < 2 ^ 32)
  | w, .int b s => cxTyped w (.int b s)
  | _, _ => false
def cfg : StateSetting :=
  { cx with toRelSetting := rel, typed := typed, rowWrites := fun _ => [("p", { path := [] })] }
def bits (b : Nat) : Owned := .float 32 b
def post : Stated := .rel (.unchanged (deref "p"))
def ctx : PlaceCtx rel := { params := [("p", T.ref scalar)], written := ["p"] }
def info : CallInfo cfg :=
  { callee := "keep"
    contract :=
      { params := ["p"], result := "out", requires := []
        ensures := [{ route := none, body := post }] }
    values := [], refs := [("p", "r")], result := "ret", resultTy := u64, ctx, site := "call" }
def before : State cfg :=
  ({} : State cfg).applyAll [.lit "zero" (bits 0) scalar, .declare "x" "x" "zero" "x0",
    .form "r" "x" [] (T.ref scalar) none]
def after := callContinuation cfg before info
def store (b : Nat) := storeOf [("x", .owned (bits b))]
def a (b : Nat) : ArrivalAt cfg :=
  { entry := store 0, store := store b, history := [rootOf "p"],
    took := fun _ => none, place := fun r => some (pl r) }
def frame (b : Nat) : RelFrame rel :=
  returnFrame cfg [{ name := "p", root := rootOf "p", ty := T.ref scalar, held := .ref (pl "x") }]
    { name := "out", root := rootOf "out", ty := u64, held := o 0 } (store 0) (store b) (a b).history
def v (b : Nat) : SValuation :=
  { base := fun _ => none, own := fun x => [("ret", o 0), ("call write 0#0", Held.owned (bits b))].lookup x,
    place := (a b).place, took := (a b).took }
def failures (b : Nat) := (checkCovers cfg after (a b) (v b) (fun _ => "")).problems

#guard !rel.isEquality scalar
#guard (statedFailure rel ctx .postcondition post).isNone
#guard before.WellFormed && info.formedIn before && after.WellFormed
#guard (checkCovers cfg before (a 0) (v 0) (fun _ => "")).problems.isEmpty
#guard (bits 0).same (bits 0) && !eqValue (bits 0) (bits 0)
#guard decideStated rel (frame 0) post && !decideStated rel (frame 1) post
#guard after.facts.any (·.source == .call)
#guard (failures 0).isEmpty
#guard (failures 1).any (·.startsWith "the fact call postcondition 0")

-- The two selections can differ in content but agree in length. An
-- out-of-bounds conclusion does not suppress a separate false conclusion.
def arrays (xs : List Int) (i : Int) : RelFrame cx.toRelSetting :=
  { entry := storeOf [], now := storeOf [], history := [],
    roots := [entryOf "old" (T.arr u64) (.owned (arrV [3, 7])),
              entryOf "new" (T.arr u64) (.owned (arrV xs)),
              entryOf "idx" u64 (o i)] }

def arrayMap : ReadMap :=
  { name := fun x => if x == "i" then some "idx" else none,
    deref := fun x => if x == "p" then some "new" else none,
    entryDeref := fun x => if x == "p" then some "old" else none }

def compareAt (xs : List Int) (i : Int) (ts : List Term) : Bool :=
  let s := Stated.range { name := "unchanged", binders := [], guards := [],
                          concl := ts.map Rel.unchanged }
  match s.checkedValues cx arrayMap with
  | some body => decideStated cx.toRelSetting (arrays xs i) body
  | none => false

def elem : Term := .index (deref "p") (n "i")
#guard !cx.isEquality (T.arr u64)
#guard compareAt [3, 7] 0 [deref "p"] && !compareAt [3, 9] 0 [deref "p"]
#guard compareAt [3, 9] 0 [len (deref "p")] && !compareAt [3] 0 [len (deref "p")]
#guard compareAt [3, 9] 0 [elem] && !compareAt [3, 9] 1 [elem]
#guard compareAt [3, 9] 2 [elem] && !compareAt [3, 9] 2 [elem, deref "p"]

end UnchangedBits

/-! ## Two versions of different kinds under `bnot`

`P unchanged` compares the two versions with `Owned.same`, which is false of
an integer and an aggregate. The rewrite reads the two versions as values of
the state and compares them in a `paired` relation, which must be false of
the two as well, so that `bnot` of it holds exactly where the source's does
(`ReadMapMeans`). The setting types an integer and an aggregate with no part
at `pair`, a type with no range and no variants; no law of `StateLaws`
constrains `typed` at such a type, so the integer is no value of a ranged
type. Both versions are typed values of the referent's type, as the
observation of each selection checks. -/

namespace PairedShapes

def rel : RelSetting := { RelProbe.setting with field := fun _ _ => none, carries := fun _ => [] }
def typed : Owned → T → Bool
  | .int 64 false _, .pair => true
  | .agg false 0 .nil, .pair => true
  | w, ty => cxTyped w ty
def cfg : StateSetting := { cx with toRelSetting := rel, typed := typed }
def empty : Owned := .agg false 0 .nil
def post : Stated := .rel (.truth1 .bnot (.unchanged (deref "p")))
def ctx : PlaceCtx rel := { params := [("p", T.ref T.pair)], written := ["p"] }
def source : RelFrame rel :=
  { entry := storeOf [("x", .owned empty)], now := storeOf [("x", o 0)], history := [rootOf "p"],
    roots := [{ name := "p", root := rootOf "p", held := .ref (pl "x"), ty := T.ref T.pair }] }
def values : RelFrame rel :=
  { entry := storeOf [], now := storeOf [], history := [],
    roots := [{ name := "now", root := rootOf "now", held := o 0, ty := T.pair },
              { name := "old", root := rootOf "old", held := .owned empty, ty := T.pair }] }
def m : ReadMap :=
  { deref := fun x => if x == "p" then some "now" else none,
    entryDeref := fun x => if x == "p" then some "old" else none }
def body : Option Stated := post.checkedValues cfg m

#guard (statedFailure rel ctx .postcondition post).isNone
#guard typedHeld cfg (o 0) T.pair && typedHeld cfg (.owned empty) T.pair
#guard post.readUses.all fun u => (u.mapped m).isSome
#guard decideStated rel source post
#guard body.any fun b => decideStated rel values b

end PairedShapes

/-! ## A range's length in a domain query

The rewrite reads a range's `len` as the value of its captured length, of
type `u64`, while the read `p^.len` has a type only where the referent's
type has the measure `len`. The frame's referent type `pair` here has
elements but no `len`, so the source's query has no operand type and no
truth value, while its rewrite holds. Formation judges the clause in the
place's context, where `p` refers to an array; nothing ties the frame's
types to it. -/

namespace RangeLength

def rel : RelSetting :=
  { RelProbe.setting with element := fun t => match t with | .pair => some u64 | t => tElement t }
def cfg : StateSetting := { cx with toRelSetting := rel }
def clause : Stated := .rel (.defined "+defined" (len (deref "p")) (lit 0))
def ctx : PlaceCtx rel := { params := [("p", T.ref (T.arr u64))] }
def source : RelFrame rel :=
  { entry := storeOf [("a", o 5)], now := storeOf [("a", o 5)], history := [rootOf "p"],
    roots := [{ name := "p", root := rootOf "p", held := .range (pl "x").run [pl "a"], ty := T.ref T.pair }] }
def values : RelFrame rel :=
  { entry := storeOf [], now := storeOf [], history := [],
    roots := [{ name := "n", root := rootOf "n", held := o 1, ty := u64 }] }
def m : ReadMap :=
  { deref := fun x => if x == "p" then some "cur" else none,
    length := fun x => if x == "p" then some "n" else none }
def body : Option Stated := clause.checkedValues cfg m

#guard (statedFailure rel ctx .requirement clause).isNone
#guard clause.readUses.all fun u => (u.mapped m).isSome
-- The setting gives `pair` elements and no `len`, which `StateLaws.element_len`
-- excludes, and the source and its rewrite disagree.
#guard (rel.element T.pair).isSome && !rel.hasMeasure T.pair "len"
#guard !decideStated rel source clause && body.any fun b => decideStated rel values b

-- Where the referent's type has elements and `len`, as at an array, both hold.
def arrSource : RelFrame rel :=
  { source with roots := [{ name := "p", root := rootOf "p", held := .range (pl "x").run [pl "a"],
                            ty := T.ref (T.arr u64) }] }
#guard rel.hasMeasure (T.arr u64) "len"
#guard decideStated rel arrSource clause && body.any fun b => decideStated rel values b

end RangeLength

/-! ## A range's element place holding a reference

The rewrite reads a range's elements from the private vector of its
capture, which holds no content where an element place holds no owned
value. The read through the range itself is defined wherever the store
holds anything at the element's place, a reference too. Here the element
place holds a reference: the source's conclusion reads a defined element
with no value and fails, while the rewrite's element is undefined and its
conclusion holds vacuously. -/

namespace RangeHeldElement

def held (h : Held) : Store := storeOf [("a", h)]
def clause : Stated :=
  .range { name := "elems", binders := [{ var := "k", lo := lit 0, hi := lit 1 }], guards := [],
           concl := [.cmp .eq (.index (deref "p") (n "k")) (lit 0)] }
def source (h : Held) : RelFrame cx.toRelSetting :=
  { entry := held h, now := held h, history := [rootOf "p"],
    roots := [{ name := "p", root := rootOf "p", held := .range (pl "x").run [pl "a"], ty := T.ref (T.arr u64) }] }
def values (h : Held) : RelFrame cx.toRelSetting :=
  { entry := storeOf [], now := storeOf [], history := [],
    roots := [{ name := "cur", root := rootOf "cur", held := .owned (projectRange (held h) [pl "a"]),
                ty := cx.projectionTy (T.arr u64) }] }
def m : ReadMap :=
  { deref := fun x => if x == "p" then some "cur" else none,
    length := fun x => if x == "p" then some "n" else none }
def body : Option Stated := clause.checkedValues cx m
def agree (h : Held) : Bool :=
  decideStated cx.toRelSetting (source h) clause == body.any fun b => decideStated cx.toRelSetting (values h) b

#guard clause.readUses.all fun u => (u.mapped m).isSome
-- The element place holds a reference, which the agreement now excludes, and
-- the source and its rewrite disagree.
#guard (held (.ref (pl "z"))).get? (pl "a") |>.isSome
#guard (ownedAt (held (.ref (pl "z"))) (pl "a")).isNone
#guard !agree (.ref (pl "z"))
-- An element place holding an owned value or nothing: they agree.
#guard agree (o 0) && agree (o 5)

end RangeHeldElement

/-! ## A referent selection of a bound variable

Formation types a range clause's bound variable as an integer and judges a
referent selection of it by that type's referent. A setting that gives the
integer type a referent forms `i^`, whose selection the map reads as a value
of the state while the source reads the bound variable, which has no
referent: the source's conclusion holds vacuously and its rewrite fails. -/

namespace BoundReferent

def rel : RelSetting :=
  { RelProbe.setting with
    referent := fun t => match t with | .int 64 true => some u64 | t => tReferent t }
def cfg : StateSetting := { cx with toRelSetting := rel }
def clause : Stated :=
  .range { name := "bound", binders := [{ var := "i", lo := lit 0, hi := lit 1 }], guards := [],
           concl := [.cmp .eq (deref "i") (lit 3)] }
def ctx : PlaceCtx rel := { params := [("i", T.ref u64)] }
def source : RelFrame rel :=
  { entry := storeOf [("x", o 4)], now := storeOf [("x", o 4)], history := [rootOf "i"],
    roots := [{ name := "i", root := rootOf "i", held := .ref (pl "x"), ty := T.ref u64 }] }
def values : RelFrame rel :=
  { entry := storeOf [], now := storeOf [], history := [],
    roots := [{ name := "y", root := rootOf "y", held := o 4, ty := u64 }] }
def m : ReadMap := { deref := fun x => if x == "i" then some "y" else none }
def body : Option Stated := clause.checkedValues cfg m

#guard (statedFailure rel ctx .requirement clause).isNone
#guard clause.readUses.all fun u => (u.mapped m).isSome
-- The setting gives an integer type a referent, which
-- `StateLaws.int_no_referent` excludes, and the source and its rewrite
-- disagree.
#guard (rel.referent (rel.int 64 true)).isSome
#guard decideStated rel source clause && !(body.any fun b => decideStated rel values b)
-- Where the integer type has no referent, formation refuses the clause.
#guard (statedFailure RelProbe.setting { params := [("i", T.ref u64)] } .requirement clause).isSome

end BoundReferent

/-! ## A stepped read in the second range's bound

The clause binds i before evaluating xs[i]. Erasing the scope of
the read loses that binder in both an ordinary and a routed clause.
Index 0 exists and index 1 does not. -/

namespace EarlierBinder

def elem : Term := .index (n "xs") (n "i")
def body (endI : Int) : Stated :=
  .range
    { name := "bounds"
      binders := [{ var := "i", lo := lit 0, hi := lit endI }, { var := "j", lo := lit 0, hi := elem }]
      guards := [], concl := [.cmp .le (lit 0) (n "j")] }
def rt : Route := { result := none, variant := "Branch", binds := [{ field := "t", bound := "xs" }] }
def contract (route : Option Route) : Contract :=
  { params := if route.isSome then [] else ["xs"], result := "out", requires := [],
    ensures := [{ route, body := body 1 }] }
def owed (route : Option Route) :=
  owedAtExit (contract route) { mayHold := some [1] } false (fun _ => some 1)
def flat (σ : StateSetting) (f : RelFrame σ.toRelSetting) (route : Option Route) : Bool :=
  match owed route with
  | [.scopedDefined .postcondition 0 [b] t, _] =>
    b.var == "i" && b.lo.beq (lit 0) && b.hi.beq (lit 1) &&
    t.beq elem && ((body 1).owedReads.map (·.beq elem)) == [true] &&
    !frameReads σ f (Obligation.defined .postcondition 0 t).rootReads &&
    !t.definedIn σ.toRelSetting f && t.definedIn σ.toRelSetting (f.bind "i" 0) &&
    !t.definedIn σ.toRelSetting (f.bind "i" 1)
  | _ => false
def xs := arrV [2]
def ordinary : RelFrame cx.toRelSetting :=
  returnFrame cx [entryOf "xs" (T.arr u64) (.owned xs)] (entryOf "out" T.insn (.owned (jump 4)))
    (storeOf []) (storeOf []) []

#guard (statedFailure cx.toRelSetting { params := [("xs", T.arr u64)] } .postcondition (body 1)).isNone
#guard decideStated cx.toRelSetting ordinary (body 1) && !decideStated cx.toRelSetting ordinary (body 2)
#guard flat cx ordinary none
#guard (owed none).all fun goal => frameReads cx ordinary goal.rootReads

-- Here the field t of Branch is an array.
def arrayPayload : T → String → String → Option (Nat × T)
  | .insn, "Branch", "t" => some (0, T.arr u64)
  | ty, variant, field => tPayloadField ty variant field
def rel : RelSetting := { RelProbe.setting with payloadField := arrayPayload }
def cfg : StateSetting := { cx with toRelSetting := rel }
def ctx : PlaceCtx rel := { results := [("out", T.insn)] }
def value := Owned.agg false 1 (Parts.ofList [some xs, some (u 6)])
def bare : RelFrame rel :=
  { now := storeOf [], entry := storeOf [], history := [],
    roots := [{ name := "out", root := rootOf "out", ty := T.insn, held := .owned value }] }
def selected : RelFrame rel :=
  { bare with roots := { name := "xs", root := rootOf "xs", ty := T.arr u64, held := .owned xs } :: bare.roots }

#guard (routeFailure rel ctx rt).isNone && (statedFailure rel (routedCtx rel ctx rt) .postcondition (body 1)).isNone
#guard decideStated rel selected (body 1) && !decideStated rel selected (body 2)
#guard decideStated rel bare ((Ensures.mk (some rt) (body 1)).atResult "out").1
#guard flat cfg selected (some rt)
#guard (owed (some rt)).all fun goal => frameReads cfg selected goal.rootReads

def domains (σ : RelSetting) (f : RelFrame σ) (route : Option Route) (k : Int) : Bool :=
  let c := { contract route with ensures := [{ route, body := body k }] }
  match owedAtExit c { mayHold := some [1] } false (fun _ => some 1) with
  | [.scopedDefined .postcondition 0 bs t, _] => decideDefinedFrom σ t f bs
  | _ => false

#guard domains cx.toRelSetting ordinary none 1 && !domains cx.toRelSetting ordinary none 2
#guard domains rel selected (some rt) 1 && !domains rel selected (some rt) 2
#guard domains cx.toRelSetting ordinary none 0 && domains rel selected (some rt) 0
#guard !domains rel bare (some rt) 1
#guard !(owed (some rt)).all fun goal => frameReads cfg bare goal.rootReads
#guard !decideDefinedFrom rel elem selected [{ var := "i", lo := lit 0, hi := n "missing" }]
#guard !decideDefinedFrom rel elem selected [{ var := "i", lo := n "missing", hi := lit 0 }]
#guard !(ObligationProblem.derives (σ := cfg) {} (.scopedDefined .postcondition 0
  [{ var := "i", lo := lit 0, hi := lit 2 }] elem))

-- The field belongs to the route for both the bound's read and the body.
def fSig : EntrySig cfg := { fn := "f", params := [], ctx, contract := contract (some rt) }
def atExit : State cfg := (stateAtEntry cfg fSig).addValue "ret" .own T.insn
#guard (owed (some rt)).all fun goal =>
  ((exitState fSig atExit "ret" goal).names.lookup "xs").isSome

-- An ordinary stepped read in the same payload has no preceding binder.
def first : Stated := .rel (.cmp .le (.index (n "xs") (lit 0)) (lit 2))
def firstSig : EntrySig cfg :=
  { fSig with contract := { fSig.contract with ensures := [{ route := some rt, body := first }] } }
#guard (owedAtExit firstSig.contract { mayHold := some [1] } false (fun _ => some 1)).all fun goal =>
  ((exitState firstSig atExit "ret" goal).names.lookup "xs").isSome

-- Two clauses of one variant use different field binders. The ordinary
-- clause uses neither, even when the returned variant selects both.
def otherRoute := { rt with binds := [{ field := "t", bound := "ys" }] }
def mixed : EntrySig cfg := { fSig with contract := { fSig.contract with ensures :=
  [{ route := some rt, body := body 1 },
   { route := some otherRoute, body := first.substMany [("xs", n "ys")] },
   { route := none, body := .rel (.cmp .eq (lit 0) (lit 0)) }] } }
def mixedGoals := owedAtExit mixed.contract { mayHold := none } false (fun _ => some 1)
#guard mixedGoals.length == 5 && mixedGoals.all (exitReads cfg mixed.contract bare)
#guard mixedGoals.zipIdx.all fun (goal, k) =>
  let names := (exitState mixed atExit "ret" goal).names
  (names.lookup "xs").isSome == decide (k < 2) && (names.lookup "ys").isSome == (k == 2 || k == 3)
#guard (owedAtExit mixed.contract (.propagated 0) false (fun _ => some 1)).length == 1

end EarlierBinder

/-! ## The parameter named result and the result named out

Both spellings of the parameter must read 3 in both views. The result
always reads the returned Branch. -/

namespace ExitRootRoles

def fSig (x : String) : EntrySig stSetting :=
  { fn := "f", params := [(x, u64, false)], ctx := {},
    contract :=
      { params := [x], result := "out", requires := []
        ensures := [{ route := some OnRoute.rRoute, body := OnRoute.rBody }] } }
def st (x : String) : St := (stateAtEntry stSetting (fSig x)).addValue "ret" .own T.insn
def a (x : String) := arrive [(x, o 3)]
def v (x : String) := witness (a x) [(entryVerName x, u 3)] [("ret", .owned (branch 4 6))]
def ordinary (x : String) :=
  returnFrame stSetting [entryOf x u64 (o 3)] (entryOf "out" T.insn (.owned (branch 4 6)))
    (a x).entry (a x).store []
def selected (x : String) : RelFrame stSetting.toRelSetting :=
  { ordinary x with
    roots := List.append (ordinary x).roots [entryOf "bt" u64 (o 4), entryOf "bc" u64 (o 6)] }
def view (x : String) := exitView (fSig x) (st x) "ret"
def routed (x : String) := exitState (fSig x) (st x) "ret" (.routed 0 1 OnRoute.rBody)
def reads (x : String) (s : St) (y : String) (h : Held) : Bool :=
  let ver := (s.names.lookup y).bind s.rootVer
  sameHeld (ver.bind (contentIn (evalAll stSetting (viewValuation (st x) s (v x)) s))) (some h)
def models (x : String) (s : St) (f : RelFrame stSetting.toRelSetting) :=
  (modelsProblems s f (viewValuation (st x) s (v x))).isEmpty

#guard covered (st "result") (a "result") (v "result")
#guard [view "result", routed "result"].all fun s =>
  reads "result" s "out" (.owned (branch 4 6)) && reads "result" s "result" (o 3)
#guard models "result" (view "result") (ordinary "result") && models "result" (routed "result") (selected "result")
#guard [view "arg", routed "arg"].all fun s =>
  reads "arg" s "out" (.owned (branch 4 6)) && reads "arg" s "arg" (o 3)
#guard models "arg" (view "arg") (ordinary "arg") && models "arg" (routed "arg") (selected "arg")

-- A payload temporary must avoid a pre-existing node and the temporary
-- for the whole result created during this same extension.
def payloadFrame := OnRoute.frame (branch 4 6) 4 6
def payloadGoal := Obligation.routed 0 1 OnRoute.rBody
#guard
  let old := OnRoute.atExit.addValue "exit route 0 bt" (.lit (u 8)) u64
  let s := exitState OnRoute.rSig old "ret" payloadGoal
  (modelsProblems s payloadFrame OnRoute.v).isEmpty
#guard
  let old := (stateAtEntry stSetting OnRoute.rSig).addValue "bt" .own T.insn
  let w := { OnRoute.v with own := fun x => if x == "bt" then some (.owned (branch 4 6)) else none }
  let s := exitState OnRoute.rSig old "bt" payloadGoal
  (modelsProblems s payloadFrame w).isEmpty

-- A placed old root with a generated spelling stays placed.
#guard
  let old := (st "arg").setRoot "exit result" (entryVerName "arg")
  let s := exitState (fSig "arg") old "ret" payloadGoal
  let original := { v "arg" with place := fun x =>
    if x == "exit result" then some (pl "arg") else (v "arg").place x }
  let extended := viewValuation old s original
  extended.place "exit result" == some (pl "arg") &&
    s.rootVer "exit result" == some (entryVerName "arg") &&
    (modelsProblems s (selected "arg") extended).isEmpty

end ExitRootRoles

/-! ## Two selections of one length

The machine holds the selected places in order. The two one-element
references to xs have different reads on formation and after a leaf store.
Giving formRef the base and the common extent produces a plain reference
to the whole array. -/

namespace EqualExtents

def xs := arrV [3, 7]
def a : ArrivalAt cx := { arriveCx [("xs", .owned xs)] with history := [rootOf "r"] }
def later := storeOf [("xs", .owned (arrV [3, 9]))]
def captured (lo : Nat) : Held := .range (pl "xs").run [⟨rootOf "xs", [Layout.slots, lo]⟩]
def fieldFrame (lo : Nat) (s : Store) : RelFrame cx.toRelSetting :=
  { now := s, entry := a.entry, history := a.history,
    roots := [entryOf "r" (T.ref (T.arr u64)) (captured lo)] }
def atOffset (i : Int) : Term := .index (deref "r") (lit i)
def reads (f : RelFrame cx.toRelSetting) (z : Int) : Bool :=
  evalInt cx.toRelSetting f (len (deref "r")) == some 1 &&
    evalInt cx.toRelSetting f (atOffset 0) == some z &&
    !(atOffset 1).definedIn cx.toRelSetting f

#guard reads (fieldFrame 0 a.store) 3 && reads (fieldFrame 1 a.store) 7
#guard reads (fieldFrame 0 later) 3 && reads (fieldFrame 1 later) 9
#guard evalInt cx.toRelSetting (fieldFrame 1 later) (.index (.deref (.entry (n "r"))) (lit 0)) == some 7

def base : Cx := ({} : Cx).applyAll [.lit "arr" xs (T.arr u64), .declare "xs" "xs" "arr" "xs0"]
def recorded := base.perform (RetainedRead.form 1)
def memo := evalAll cx (val a []) recorded
def actual := frameOf cx recorded memo a.entry a.store a.history

#guard (RetainedRead.form 1).formedIn base && recorded.WellFormed
#guard sameHeld (contentIn memo "r") (some (.ref (pl "xs")))
#guard evalInt cx.toRelSetting actual (len (deref "r")) == some 2
#guard evalInt cx.toRelSetting actual (atOffset 0) == some 3
#guard evalInt cx.toRelSetting actual (atOffset 1) == some 7
#guard factBad recorded a (val a [])

-- The physical store supplies the slots in the order of the capture.
-- An absent element and an absent offset are different observations.
def p0 := (pl "xs").below [Layout.slots, 0]
def p1 := (pl "xs").below [Layout.slots, 1]
def projected := projV [3, 7]
#guard (projectRange a.store [p0, p1]).same projected
#guard !(projectRange a.store [p1, p0]).same projected
#guard (projectRange later [p1]).same (projV [9])
#guard (projectRange later []).same (projV [])
#guard ((projectSlots (storeOf []) [p1]).get? 0).isSome
#guard ((projectSlots later [p1]).get? 1).isNone

-- A fresh observation can read 9 without rebinding the earlier 7.
def seven : Cx := base.addValue "old" .own u64
def atSeven := val a [] [("old", o 7)]
def published : Cx := seven.addFact "seven" [] (.rel (.cmp .eq (n "old") (lit 7))) .entry
#guard covers published a atSeven
#guard covers published a (atSeven.supply [("new", later.get? p1)])
#guard sameHeld ((atSeven.supply [("new", later.get? p1)]).own "new") (some (o 9))
#guard factBad published a (atSeven.supply [("old", later.get? p1)])

-- Check REF-4 on a machine array whose slots live below the descriptor.
-- In particular the place of offset zero is not the length word.
def storage (second : Int) : Owned :=
  .agg false 0 (Parts.ofList [some (u 2), some (u 2), some (u 0), some (projV [3, second])])
#guard cxTyped (storage 7) T.wordStorage && !cxTyped (storage 7) (T.projection u64)
#guard cxTyped projected (T.projection u64) && !cxTyped projected T.wordStorage
#guard cxTyped xs (T.arr u64) && !cxTyped projected (T.arr u64)
#guard asT (cx.projectionTy T.wordStorage) == T.projection u64
def machine : ArrivalAt cx :=
  { arriveCx [("xs", .owned (storage 7))] with history := [rootOf "r"] }
def slot (i : Nat) : Place := (pl "xs").below [Layout.slots, i]
def operands : Cx := ({} : Cx).applyAll
  [.lit "data" (storage 7) T.wordStorage, .declare "xs" "xs" "data" "xs0",
   .lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "i2" (u 2) u64]
def refTy := T.ref (T.arr u64)
def slice (lo hi : String) (parent : Option String := none) : Capture :=
  .interval .contiguous lo hi parent
def formSlice (c : Capture) (k : Int) : Act cx :=
  .formRange "r" "size" "xs" [] refTy c (lit k)
def witnessFor (es : List Place) (k : Int) := val machine []
  [("r", .range (pl "xs").run es), ("size", o k)]
def realizesSlice (c : Capture) (es : List Place) (k : Int) : Bool :=
  let v := witnessFor es k
  let act := formSlice c k
  let st := operands.perform act
  act.formedIn operands && st.WellFormed && covers st machine v &&
    rangeAt cx operands v machine "r" "xs" [] refTy c (lit k)
def left := slice "i0" "i1"
def right := slice "i1" "i2"
def whole := slice "i0" "i2"

-- The version recorded in a reference is a node dependency. A root
-- spelling alone cannot supply it, including at a payload reborrow.
def missing := base.setRoot "xs" "gone"
#guard !missing.WellFormed && !(missing.perform (RetainedRead.form 2)).WellFormed
#guard readsOlder missing.nodes && !readsOlder (missing.perform (RetainedRead.form 2)).nodes
#guard !(RetainedRead.form 2).formedIn missing
#guard !(formSlice left 1).formedIn (operands.setRoot "xs" "gone")
def insnRef := ({} : Cx).applyAll [.own "arg" T.insn,
  .declare "op" "op" "arg" "op0", .form "r" "op" [] (T.ref T.insn) none]
def payload : Act cx := .refPart "p" "r" [.payload "Branch" "t"] (T.ref u64)
#guard insnRef.WellFormed && payload.formedIn insnRef && (insnRef.perform payload).WellFormed
#guard !payload.formedIn (insnRef.setRoot "op" "gone")
def missingField : Act cx := .form "r" "xs" [.field "missing"] refTy (some (lit 2))
#guard !(base.perform missingField).WellFormed
#guard !missingField.formedIn base

-- An index can be an alias. Both the physical place and the new node
-- must read the value it names, even through a reference.
def indexed := (base.perform (.lit "ix" (u 1) u64)).alias "j" "ix"
def pointed : Act cx := .form "point" "xs" [.index "j"] (T.ref u64) none
def directWrite : Act cx := .write "xs" [.index "j"] (.value "ix") "xs1"
def refState := indexed.perform (.form "whole" "xs" [] refTy none)
def viaRef : Act cx := .through "whole" [.index "j"] (.value "ix") "update"
#guard indexed.WellFormed && pointed.formedIn indexed && directWrite.formedIn indexed
#guard !(.own "j" u64 : Act cx).formedIn indexed
#guard (indexed.perform pointed).WellFormed
#guard sameHeld (contentIn (evalAll cx (val a []) (indexed.perform pointed)) "point") (some (.ref p1))
#guard placeUnder cx indexed (val a []) "xs" [.index "j"] == some p1
#guard (indexed.perform directWrite).WellFormed
#guard sameHeld (contentIn (evalAll cx (val a []) (indexed.perform directWrite)) "xs1")
  (some (.owned (arrV [3, 1])))
#guard refState.WellFormed && viaRef.formedIn refState
#guard (refState.perform viaRef).WellFormed
#guard (refState.singleTarget "whole").any fun t =>
  throughPlace cx refState (val a []) a.store "whole" t [.index "j"] == some p1
#guard sameHeld (contentIn (evalAll cx (val a []) (refState.perform viaRef)) "update?0")
  (some (.owned (arrV [3, 1])))

#guard realizesSlice left [slot 0] 1 && realizesSlice right [slot 1] 1
#guard realizesSlice whole [slot 0, slot 1] 2
#guard realizesSlice (slice "i2" "i2") [] 0
#guard !realizesSlice left [slot 1] 1 && !realizesSlice whole [slot 1, slot 0] 2
#guard !realizesSlice right [slot 1] 2 && !realizesSlice (slice "i2" "i1") [] 0
#guard !(formSlice (slice "missing" "i1") 1).formedIn operands
#guard !rangeAt cx operands (witnessFor [slot 0] 1) machine "r" "xs" [] refTy
  (.interval .run "i0" "i1" none) (lit 1)
#guard !rangeAt cx operands (witnessFor [slot 0] 1) machine "r" "xs" [] refTy left (lit 2)
#guard [left, right].zipIdx.all fun (c, i) =>
  let st := operands.perform (formSlice c 1)
  let v := witnessFor [slot i] 1
  let f := frameOf cx st (evalAll cx v st) machine.entry machine.store machine.history
  let after := storeOf [("xs", .owned (storage 9))]
  reads f (if i == 0 then 3 else 7) && reads { f with now := after } (if i == 0 then 3 else 9) &&
    evalInt cx.toRelSetting { f with now := after }
      (.index (.deref (.entry (n "r"))) (lit 0)) == some (if i == 0 then 3 else 7)

def parentState := operands.perform (formSlice whole 2)
def subslice := slice "i1" "i2" (some "r")
def child : Act cx := .formRange "s" "length" "xs" [] refTy subslice (lit 1)
def subVal (i : Nat) :=
  (witnessFor [slot 0, slot 1] 2).supply
    [("s", some (.range (pl "xs").run [slot i])), ("length", some (o 1))]
#guard child.formedIn parentState && (parentState.perform child).WellFormed
-- The root list carries no binding. TemporaryCapture supplies the trace
-- for both the matching and the wrong child below this parent.
#guard !rangeAt cx parentState (subVal 1) machine "s" "xs" [] refTy subslice (lit 1)
#guard !(formSlice subslice 1).formedIn operands

-- The first offset of a subrange updates the second physical element.
-- The outer descriptor and the first element keep their old contents.
def withChild := (parentState.perform child).perform (.lit "nine" (u 9) u64)
def storeNine : Act cx := .through "s" [.index "i0"] (.value "nine") "write"
def changed : ArrivalAt cx :=
  { machine with store := storeOf [("xs", .owned (storage 9))] }
def written := withChild.perform storeNine

#guard withChild.WellFormed && storeNine.formedIn withChild && covers withChild machine (subVal 1)
#guard (machine.store.put (slot 1) (some (o 9))).any fun s =>
  sameHeld (s.get? (pl "xs")) (changed.store.get? (pl "xs"))
#guard covers written changed (subVal 1)
#guard sameHeld (contentIn (evalAll cx (subVal 1) written) "write?0") (some (.owned (storage 9)))
#guard !(Act.through "s" [] (.value "nine") "whole").formedIn withChild

-- Compare a mapped selection with the frame of the reference. This
-- uses the checked rewrite for all three operations on the selection.
def named (c : Capture) := (operands.perform (formSlice c 1)).perform (.declare "r" "r" "r" "binding")
def mappedAt (st : Cx) (v : SValuation) (i : Int) (term : Term) : Bool :=
  let (t, m) := st.valuesFor ["r"]
  let f := frameOf cx t (evalAll cx v t) machine.entry machine.store machine.history
  let s := Stated.rel (.cmp .eq term (lit i))
  (s.checkedValues cx m).any fun body => decideStated cx.toRelSetting f body

#guard [left, right].zipIdx.all fun (c, i) =>
  mappedAt (named c) (witnessFor [slot i] 1) 1 (len (deref "r"))
#guard [left, right].zipIdx.all fun (c, i) =>
  mappedAt (named c) (witnessFor [slot i] 1) (if i == 0 then 3 else 7) (atOffset 0)
#guard !(Term.toValues ((named right).valuesFor ["r"]).2 [] (atOffset 1)).definedIn cx.toRelSetting
  (let t := ((named right).valuesFor ["r"]).1
   frameOf cx t (evalAll cx (witnessFor [slot 1] 1) t) machine.entry machine.store machine.history)

#guard (withChild.singleTarget "s").any fun t =>
  throughPlace cx withChild (subVal 1) machine.store "s" t [.index "i0"] == some (slot 1) &&
  (throughPlace cx withChild (subVal 1) machine.store "s" t [.index "i1"]).isNone &&
  rowPlaces cx withChild (subVal 1) machine.store "s" t { path := [] } == some [slot 1]
#guard rangeAddress cx withChild (subVal 1) (withChild.rangeSource "xs" "s") [.index "i0"] ==
  some (slot 1, [Layout.slots, 1])

-- Slicing a formal indexes its projection, even though the same
-- element in the machine array lies below the slots descriptor.
def logical : RangeSource := ⟨"p^", "s", some "p", []⟩
def parentHeld : Option Held := some (.range (pl "xs").run [slot 0, slot 1])
def childHeld : Option Held := some (.range (pl "xs").run [slot 1])
#guard logical.versionPath none parentHeld (slot 1) == some [1]
#guard (logical.versionPath none childHeld (slot 0)).isNone
#guard (logical.contents none parentHeld childHeld (some projected)).any (·.same (projV [7]))
-- A call that writes the whole subrange takes only its slot of the
-- returned capture, whatever the entries before it left there.
def takenFrom (before old input : List Int) : Option Held :=
  logical.applyRegion cx { path := [] } [] none parentHeld childHeld (some refTy) (some (projV before))
    (some (projV old)) (some (.owned (projV input)))
#guard sameHeld (takenFrom [3, 7] [3, 7] [8, 9]) (some (.owned (projV [3, 9])))
#guard sameHeld (takenFrom [3, 7] [4, 5] [8, 9]) (some (.owned (projV [4, 9])))

def oldRead : Stated := .rel (.cmp .eq (atOffset 0) (lit 7))
def beforeWrite : Cx :=
  let (st, m) := (named right).valuesFor ["r"]
  (st.addMapped "first" oldRead m .entry).perform (.lit "nine" (u 9) u64)
def afterWrite : Cx := beforeWrite.perform (.through "r" [.index "i0"] (.value "nine") "w")
def withBinding (second : Int) : ArrivalAt cx :=
  { machine with store := storeOf [("xs", .owned (storage second)), ("r", .range (pl "xs").run [slot 1])] }

#guard beforeWrite.facts.any (·.id == "first")
#guard covers beforeWrite (withBinding 7) (witnessFor [slot 1] 1)
#guard covers afterWrite (withBinding 9) (witnessFor [slot 1] 1)
#guard !covers afterWrite (withBinding 7) (witnessFor [slot 1] 1)
#guard
  let (st, m) := afterWrite.valuesFor ["r"] (fun _ => some "xs0")
  let v := witnessFor [slot 1] 1
  let f := frameOf cx st (evalAll cx v st) machine.entry (withBinding 9).store machine.history
  let matchesValue := fun t z => ((Stated.rel (.cmp .eq t (lit z))).checkedValues cx m).any
    (decideStated cx.toRelSetting f)
  matchesValue (atOffset 0) 9 && !matchesValue (atOffset 0) 7 &&
    matchesValue (.index (.deref (.entry (n "r"))) (lit 0)) 7 &&
    matchesValue (len (deref "r")) 1 && !(Term.toValues m [] (atOffset 1)).definedIn cx.toRelSetting f

-- Both intervals use the same read of the parameter cut. Its later
-- version is 0, but the intervals still meet at the captured 1.
def atCut : Cx := (entryRoots cx (sigOf [("cut", u64, false)])).applyAll
  [.lit "data" (storage 7) T.wordStorage, .declare "xs" "xs" "data" "xs0",
   .lit "i0" (u 0) u64, .lit "i2" (u 2) u64, .read "mid" "cut" []]
def slices : List (Act cx) :=
  [.formRange "l" "lsize" "xs" [] refTy (slice "i0" "mid") (lit 1),
   formSlice (slice "mid" "i2") 1,
   .declare "l" "l" "l" "l0", .declare "r" "r" "r" "r0"]
def splitState := atCut.applyAll slices
def moveCut : List (Act cx) := [.write "cut" [] (.value "i0") "cut1", .read "current" "cut" []]
def afterCut := splitState.applyAll moveCut
def cutArrival (k : Int) : ArrivalAt cx :=
  { arriveCx [("cut", o k), ("xs", .owned (storage 7)),
      ("l", .range (pl "xs").run [slot 0]), ("r", .range (pl "xs").run [slot 1])] with
    entry := storeOf [("cut", o 1)], history := [rootOf "l", rootOf "r"] }
def cutVal := val (cutArrival 1) [("entry cut", u 1)]
  [("l", .range (pl "xs").run [slot 0]), ("lsize", o 1), ("r", .range (pl "xs").run [slot 1]), ("size", o 1)]

def stillSplit (st : Cx) (a : ArrivalAt cx) : Bool :=
  let (t, m) := st.valuesFor ["l", "r"]
  let memo := evalAll cx cutVal t
  let f := frameOf cx t memo a.entry a.store a.history
  let readsAs := fun term z =>
    ((Stated.rel (.cmp .eq term (lit z))).checkedValues cx m).any (decideStated cx.toRelSetting f)
  st.WellFormed && covers st a cutVal && covers t a cutVal &&
    [("l", 0, 3), ("r", 1, 7)].all fun (x, i, z) =>
      sameHeld (contentIn memo x) (some (.range (pl "xs").run [slot i])) &&
      readsAs (len (deref x)) 1 && readsAs (.index (deref x) (lit 0)) z

#guard atCut.actsFormed slices && splitState.actsFormed moveCut
#guard rangeAt cx atCut cutVal (cutArrival 1) "l" "xs" [] refTy (slice "i0" "mid") (lit 1)
#guard rangeAt cx (atCut.applyAll (slices.take 1)) cutVal (cutArrival 1)
  "r" "xs" [] refTy (slice "mid" "i2") (lit 1)
#guard stillSplit splitState (cutArrival 1) && stillSplit afterCut (cutArrival 0)
#guard !covers afterCut (cutArrival 1) cutVal
#guard
  let memo := evalAll cx cutVal afterCut
  afterCut.rootVer "cut" == some "cut1" && intIn memo (afterCut.canon "current") == some 0 &&
    intIn memo (afterCut.canon "mid") == some 1 &&
    !rangeAt cx afterCut cutVal (cutArrival 0) "r" "xs" [] refTy (slice "current" "i2") (lit 1)

-- Either use the evaluated temporary directly or read back the
-- binding holding it. The machine stores here include the fresh
-- parameter binding, with its own validity root.
def passed : Held := .range (pl "xs").run [slot 1]
def argName (direct : Bool) := if direct then "r" else "arg"
def sending (direct : Bool) : Cx :=
  if direct then operands.perform (formSlice right 1)
  else (named right).perform (.read "arg" "r" [])
def receivingAt (h : Held) : ArrivalAt cx :=
  { arriveCx [("xs", .owned (storage 7)), ("p", h)] [] [("p^", "xs")] with
    history := [rootOf "p"] }
def receiving := receivingAt passed
def lookupCall (direct : Bool) : CallInfo cx :=
  let check := fun t i => ({ route := none, body := .rel (.cmp .eq t (lit i)) } : Ensures)
  { callee := "lookup", values := [], refs := [("p", argName direct)],
    ctx := { params := [("p", refTy)] },
    contract :=
      { params := ["p"], result := "out", requires := [],
        ensures := [check (len (deref "p")) 1, check (.index (deref "p") (lit 0)) 7] },
    result := "ret", resultTy := u64, site := "lookup" }
def lookupSig : EntrySig cx :=
  { fn := "lookup", params := [("p", refTy, true)], ranges := [("p", .contiguous)],
    ctx := (lookupCall true).ctx, contract := (lookupCall true).contract }
def callerArg (direct : Bool) (sent received : Held) (history : List Root) : RelFrame setting :=
  { entry := machine.entry, now := (receivingAt received).store, history,
    roots := [RelProbe.entryOf (argName direct) refTy sent] }
def recipient := entryFrame cx lookupSig receiving

private theorem lookup_miss {x y : String} {held : Held} (hne : x ≠ y) :
    [RelProbe.entryOf y refTy held].find? (·.name == x) = none := by
  have hb : ((RelProbe.entryOf y refTy held).name == x) = false := by
    change (y == x) = false
    simpa using hne.symm
  rw [List.find?_cons, hb] <;> rfl

def bindsRange (direct : Bool) (sent received : Held) (history : List Root) : Prop :=
  ArgsBind setting (callerArg direct sent received history) (entryFrame cx lookupSig (receivingAt received))
    ["p"] [.name (argName direct)]

example (direct : Bool) (es : List Place) :
    bindsRange direct (.range (pl "xs").run es) (.range (pl "xs").run es) [rootOf (argName direct)] := by
  let passed := Held.range (pl "xs").run es
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro x h
    by_cases e : x = "p"
    · exact List.mem_singleton.mpr e
    · change (([RelProbe.entryOf "p" refTy passed].find? (·.name == x))).isSome = true at h
      rw [lookup_miss e] at h
      change false = true at h
      contradiction
  · intro x h
    have hp : x ≠ "p" := by
      intro eq
      subst x
      change false = true at h
      contradiction
    have hr : x ≠ argName direct := by
      intro eq
      subst x
      cases direct <;> change false = true at h <;> contradiction
    change ([RelProbe.entryOf "p" refTy passed].find? (·.name == x)) = none ∧
      ([RelProbe.entryOf (argName direct) refTy passed].find? (·.name == x)) = none
    exact ⟨lookup_miss hp, lookup_miss hr⟩
  · intro x u h
    change (x, u) ∈ [("p", Term.name (argName direct))] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, RelProbe.entryOf "p" refTy passed, rfl, ?_,
      Or.inr ⟨passed, argName direct, RelProbe.entryOf (argName direct) refTy passed, rfl, ?_, rfl, rfl,
        Or.inr ⟨(pl "xs").run, es, [], rfl⟩, ?_⟩⟩ <;> cases direct <;> rfl

-- Read the two equalities from ArgsBind itself. Changing only the caller's
-- history must fail even when both sides still hold the same range.
private theorem bindingRequires {direct : Bool} {sent : Held} {es : List Place} {history : List Root}
    (h : bindsRange direct sent (.range (pl "xs").run es) history) :
    sent = .range (pl "xs").run es ∧ history.contains (rootOf (argName direct)) = true := by
  obtain ⟨_, e, he, _, arg⟩ := h.2.2.2.2.2.2.2 "p" (.name (argName direct)) (List.mem_singleton.mpr rfl)
  change some (RelProbe.entryOf "p" refTy (.range (pl "xs").run es)) = some e at he
  obtain rfl := (Option.some.inj he).symm
  rcases arg with ⟨_, eq, _⟩ | ⟨hd, y, r, hy, hr, hs, hp, _, valid⟩
  · cases eq
  · obtain rfl := (Term.name.inj hy).symm
    have found : (callerArg direct sent (.range (pl "xs").run es) history).lookup (argName direct) =
        some (RelProbe.entryOf (argName direct) refTy sent) := by cases direct <;> rfl
    obtain rfl := Option.some.inj (hr.symm.trans found)
    exact ⟨hs.trans hp.symm, valid⟩

example (direct : Bool) :
    ¬ bindsRange direct (.range (pl "xs").run [slot 0]) passed [rootOf (argName direct)] := by
  intro h
  exact (by decide : Held.range (pl "xs").run [slot 0] ≠ passed) (bindingRequires h).1

def orderedPair := Held.range (pl "xs").run [slot 0, slot 1]
def reversedPair := Held.range (pl "xs").run [slot 1, slot 0]

example (direct : Bool) :
    ¬ bindsRange direct reversedPair orderedPair [rootOf (argName direct)] := by
  intro h
  exact (by decide : reversedPair ≠ orderedPair) (bindingRequires h).1

example (direct : Bool) : ¬ bindsRange direct passed passed [] := by
  intro h
  have bad := (bindingRequires h).2
  change false = true at bad
  contradiction

example : EntryArrival cx lookupSig receiving := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ty isRef h
    have eq : (x, ty, isRef) = ("p", refTy, true) := List.mem_singleton.mp h
    obtain ⟨rfl, rest⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact ⟨pl "p", passed, rfl, rfl, rfl, by simp,
      fun _ => ⟨rfl, pl "xs", T.arr u64, rfl, rfl, rfl⟩⟩
  · intro x ty k hx
    refine ⟨rfl, ?_⟩
    intro z h he hg
    change none = some h at hg
    contradiction
  · intro s hs
    exact False.elim (List.not_mem_nil hs)
  · intro x c hc
    exact False.elim (List.not_mem_nil hc)
  · intro u hu
    exact False.elim (List.not_mem_nil hu)

example (direct : Bool) :
    ReturnArgs cx (sending direct) (lookupCall direct) (witnessFor [slot 1] 1)
      [RelProbe.entryOf "p" refTy passed] := by
  refine ⟨rfl, by change ["out", "p"].Nodup; decide, ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨rfl, Or.inr ⟨argName direct, T.arr u64, rfl, ?_, ?_, rfl,
    Or.inr ⟨(pl "xs").run, [slot 1], [], rfl⟩⟩⟩ <;> cases direct <;> rfl

-- A return frame must still name the caller's exact selection. The two-slot
-- control distinguishes order even though the base and the set are the same.
def sendingBoth (direct : Bool) : Cx :=
  if direct then parentState else
    parentState.applyAll [.declare "r" "r" "r" "binding", .read "arg" "r" []]
def bothVal := witnessFor [slot 0, slot 1] 2

example (direct : Bool) :
    ReturnArgs cx (sendingBoth direct) (lookupCall direct) bothVal
      [RelProbe.entryOf "p" refTy orderedPair] := by
  refine ⟨rfl, by change ["out", "p"].Nodup; decide, ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨rfl, Or.inr ⟨argName direct, T.arr u64, rfl, ?_, ?_, rfl,
    Or.inr ⟨(pl "xs").run, [slot 0, slot 1], [], rfl⟩⟩⟩ <;> cases direct <;> rfl

private theorem returnedCapture {direct : Bool} {st : Cx} {v : SValuation} {es : List Place}
    (h : ReturnArgs cx st (lookupCall direct) v [RelProbe.entryOf "p" refTy (.range (pl "xs").run es)]) :
    contentIn (evalAll cx v st) (st.canon (argName direct)) = some (.range (pl "xs").run es) := by
  rcases (h.2.2 _ (List.mem_singleton.mpr rfl)).2 with ⟨_, _, _, eq, _⟩ | ⟨r, _, hr, eq, _⟩
  · cases eq
  · change some (argName direct) = some r at hr
    obtain rfl := (Option.some.inj hr).symm
    exact eq

example (direct : Bool) :
    ¬ ReturnArgs cx (sending direct) (lookupCall direct) (witnessFor [slot 1] 1)
      [RelProbe.entryOf "p" refTy (.range (pl "xs").run [slot 0])] := by
  intro h
  have bad := congrArg (fun x => sameHeld x (some passed)) (returnedCapture h)
  cases direct <;> change true = false at bad <;> contradiction

example (direct : Bool) :
    ¬ ReturnArgs cx (sendingBoth direct) (lookupCall direct) bothVal
      [RelProbe.entryOf "p" refTy reversedPair] := by
  intro h
  have bad := congrArg (fun x => sameHeld x (some orderedPair)) (returnedCapture h)
  cases direct <;> change true = false at bad <;> contradiction

#guard [false, true].all fun direct =>
  let info := lookupCall direct
  let st := sending direct
  let v := (witnessFor [slot 1] 1).supply [("ret", some (o 0))]
  let out := callContinuation cx st info
  let here := if direct then machine else withBinding 7
  info.formedIn st && out.WellFormed && covers out here v &&
    out.facts.any (·.id == "lookup postcondition 0") &&
    out.facts.any (·.id == "lookup postcondition 1") &&
    evalInt setting recipient (len (deref "p")) == some 1 &&
    evalInt setting recipient (.index (deref "p") (lit 0)) == some 7 &&
    (evalInt setting recipient (.index (deref "p") (lit 1))).isNone &&
    (evalInt setting { recipient with history := [] } (.index (deref "p") (lit 0))).isNone &&
    !sameHeld (contentIn (evalAll cx v st) (st.canon (argName direct)))
      (some (.range (pl "xs").run [slot 0]))

end EqualExtents

/-! ## An unused range and a write through another parameter

Use the flat array of the relation probes. Its two slots are the whole
projection in order. Entry constructs the binding for either kind of
capture, preserving the snapshot independently of current observations. The corresponding call and its
read/write control are overlappingRangeArgs in OwnershipCounterexamples. -/

namespace OverlappingActuals

def slot (i : Nat) := (pl "xs").below [Layout.slots, i]
def versionOf (isRange : Bool) (xs : List Int) := if isRange then projV xs else arrV xs
def capture (isRange : Bool) : Held :=
  if isRange then .range (pl "xs").run [slot 0, slot 1] else .ref (pl "xs")
def a (isRange : Bool) : ArrivalAt stSetting :=
  { arrive [("xs", .owned EqualExtents.xs), ("p", capture isRange), ("q", .ref (slot 1))] with
    place := fun r => if r == "q^" then some (slot 1) else if r == "p^" then some (pl "xs") else some (pl r)
    history := [rootOf "p", rootOf "q"] }
def v (isRange : Bool) := witness (a isRange)
  [("entry p^", versionOf isRange [3, 7]), ("entry q^", u 7)] [("&p", capture isRange)]
def fSig (r : Bool) : EntrySig stSetting :=
  { sig [("p", T.ref (T.arr u64), true), ("q", T.ref u64, true)]
      [.rel (.cmp .eq (deref "q") (lit 7))] with
    fn := "setSecond"
    ranges := if r then [("p", .contiguous)] else [] }
def before (isRange : Bool) : St :=
  (stateAtEntry stSetting (fSig isRange)).perform (.lit "nine" (u 9) u64)
def act : Act stSetting := .through "&q" [] (.value "nine") "written"
def after (isRange : Bool) := (before isRange).perform act
def put (isRange : Bool) := (a isRange).store.put (slot 1) (some (o 9))
def left (isRange : Bool) : ArrivalAt stSetting :=
  { a isRange with store := (a isRange).store.setRoot (rootOf "xs") (some (.owned (arrV [3, 9]))) }

private theorem put_second (r : Bool) :
    (a r).store.put (slot 1) (some (o 9)) = some (left r).store := by
  have hw : EqualExtents.xs.setAt [Layout.slots, 1] (some (u 9)) = some (arrV [3, 9]) := by
    rfl
  change (EqualExtents.xs.setAt [Layout.slots, 1] (some (u 9))).map
    (fun w => (a r).store.setRoot (rootOf "xs") (some (.owned w))) = _
  rw [hw] <;> rfl

#guard [false, true].all fun r =>
  let d := formalReads stSetting (fSig r) "p"
  d.rows.isEmpty && d.requirements.isEmpty && d.postconditions.isEmpty
#guard [false, true].all fun r =>
  let st := before r
  let t := after r
  let m := evalAll stSetting (v r) t
  let f := pointFrame stSetting t (v r) (left r)
  let selected := (st.targetsOf st.nodes.length "&q").filter fun d => (v r).holds d.cond
  (fSig r).formed && st.WellFormed && act.formedIn st && covered st (a r) (v r) &&
    selected.length == 1 && selected.all (fun d =>
      throughPlace stSetting st (v r) (a r).store "&q" d [] == some (slot 1) &&
      rowPlaces stSetting st (v r) (a r).store "&q" d { path := [] } == some [slot 1]) &&
    (modelsProblems st (pointFrame stSetting st (v r) (a r)) (v r)).isEmpty &&
    (st.targetsOf st.nodes.length "&q").any (fun d => d.root == "q^" && d.path.isEmpty && (v r).holds d.cond) &&
    placeUnder stSetting st (v r) "q^" [] == some (slot 1) &&
    sameHeld (contentIn (evalAll stSetting (v r) st) "nine") (some (o 9)) && (put r).isSome &&
    t.rootVer "p^" == some "entry p^" && t.rootVer "q^" == some "written?0" &&
    sameHeld (contentIn m "entry p^") (some (.owned (versionOf r [3, 7]))) &&
    sameHeld (contentIn m "entry q^") (some (o 7)) && sameHeld (contentIn m "written?0") (some (o 9)) &&
    sameHeld (f.now.get? (pl "xs")) (some (.owned (arrV [3, 9]))) &&
    sameHeld (f.now.get? (pl "p")) (some (capture r)) &&
    evalInt setting f (.index (.deref (.entry (n "p"))) (lit 1)) == some 7 &&
    evalInt setting f (.index (deref "p") (lit 1)) == some 9 &&
    apart st (a r) "q^" (slot 1) && storeTyped stSetting t (left r) &&
    constantsKept stSetting.toRelSetting (a r).store (left r).store

-- The write changes a slot p can select but has no effect or contract
-- read of. Its entry snapshot still records 7.
def describesAfter (r : Bool) : Bool :=
  let t := after r
  (modelsProblems t (pointFrame stSetting t (v r) (left r)) (v r)).isEmpty

#guard covered (after false) (left false) (v false)
#guard describesAfter false
#guard covered (after true) (left true) (v true)
#guard describesAfter true
#guard covered (stateAtEntry stSetting (fSig true)) (a true) (v true)
#guard !covered (stateAtEntry stSetting (fSig false)) (a true) (v true)

-- An unchanged capture cannot cover a false snapshot. The activation
-- records the selected slots even when no contract reads them.
#guard [false, true].all fun r =>
  let bad := { v r with base := fun x => if x == "entry p^" then some (versionOf r [3, 9]) else (v r).base x }
  !covered (after r) (left r) bad &&
    !(modelsProblems (after r) (pointFrame stSetting (after r) bad (left r)) bad).isEmpty
#guard !covered (before true) (a true) { v true with own := fun _ => some (.range (pl "xs").run [slot 1, slot 0]) }

-- The contract alone can require separation. A result subscript has
-- no value at the call, so its comparison includes every offset.
def compared (r : Bool) (idx : Term) (entryOnly : Bool := false) : St :=
  let fs := fSig r
  let sel := if entryOnly then Term.deref (.entry (n "p")) else deref "p"
  let e : Ensures := { route := none, body := .rel (.cmp .le (lit 0) (.index sel idx)) }
  entryRoots stSetting { fs with contract := { fs.contract with ensures := [e] } }

#guard [false, true].all fun r =>
  let kept := compared r (lit 0)
  let conflict := compared r (lit 1)
  let wide := compared r (n "result")
  let old := compared r (lit 1) true
  apart kept (a r) "q^" (slot 1) && !apart conflict (a r) "q^" (slot 1) &&
    !apart wide (a r) "q^" (slot 1) && apart old (a r) "q^" (slot 1) &&
    (old.formal? "p^").any (fun d => !protectedApart old (a r) d "entry p^" (slot 1) true) &&
    !joinFormed "merge" kept [kept, conflict] && joinFormed "merge" kept [kept, kept] &&
    (join stSetting "merge" kept [kept, kept]).sameFormals kept

-- The wrong current content fails with the correct entry snapshot.
#guard [false, true].all fun r =>
  let bad := { left r with store := ((left r).store.put (slot 0) (some (o 5))).getD (left r).store }
  let st := ((compared r (lit 0)).perform (.lit "nine" (u 9) u64)).perform act
  covered st (left r) (v r) && !covered st bad (v r) &&
    !(modelsProblems st (pointFrame stSetting st (v r) bad) (v r)).isEmpty

-- A selection of a field needs the path below the slot. Comparing the
-- element itself would exclude a write to its other field.
def pairSlot := slot 1
def lo := pairSlot.below [0]
def hi := pairSlot.below [1]
def pairs := storeOf [("xs", .owned (.arrayParts 2 (Parts.ofList [none, some (pairV 3 7 0)])))]
#guard pairSlot.overlaps hi && !lo.overlaps hi && hi.overlaps hi
#guard (pairs.put hi (some (o 9))).any fun s =>
  sameHeld (pairs.get? lo) (some (o 3)) && sameHeld (s.get? lo) (some (o 3)) &&
    sameHeld (s.get? hi) (some (o 9)) && !sameHeld (pairs.get? pairSlot) (s.get? pairSlot)

def pairArray : Owned := .fullArray [pairV 1 2 0, pairV 3 7 0]
def pairVersion (r : Bool) : Owned :=
  if r then .agg false 0 (Parts.ofList [some (pairV 1 2 0), some (pairV 3 7 0)]) else pairArray
def fields (r : Bool) (field : Option String) : St :=
  let fs := sig [("p", T.ref (T.arr T.pair), true)]
  let selected := Term.index (deref "p") (lit 1)
  let t := (field.map (Term.field selected)).getD selected
  let e : Ensures := { route := none, body := .rel (.unchanged t) }
  entryRoots stSetting { fs with
    ranges := if r then [("p", .contiguous)] else []
    contract := { fs.contract with ensures := [e] } }

def fieldsAt (r : Bool) : ArrivalAt stSetting :=
  { a r with store := storeOf [("xs", .owned pairArray), ("p", capture r)],
             entry := storeOf [("xs", .owned pairArray), ("p", capture r)] }
#guard [false, true].all fun r =>
  let start := fieldsAt r
  let finish := { start with store := (start.store.put hi (some (o 9))).getD start.store }
  let v0 := witness start [("entry p^", pairVersion r)] [("&p", capture r)]
  let lower := fields r (some "lo")
  let upper := fields r (some "hi")
  let whole := fields r none
  covered lower start v0 && covered lower finish v0 &&
    (modelsProblems lower (pointFrame stSetting lower v0 finish) v0).isEmpty &&
    apart lower start "q^" hi && !apart lower start "q^" pairSlot &&
    !apart upper start "q^" hi && !apart whole start "q^" hi &&
    !covered upper finish v0 && !covered whole finish v0

-- The same unprotected path is read twice at the same version of p^.
-- The first input and its fact survive the write through q.
#guard [false, true].all fun r =>
  let st := (before r).perform (.lit "k" (u 1) u64)
  let path : SPath := [.index "k"]
  let old := (st.perform (.read "old" "p^" path)).addFact "old seven" []
    (.rel (.cmp .eq (n "old") (lit 7))) .invariant
  let t := old.perform act
  let v0 := (v r).supply [("old", some (o 7)), ("new", some (o 9))]
  let finalState := t.perform (.read "new" "p^" path)
  independentRead stSetting st v0 (a r) "old" "p^" path &&
    !independentRead stSetting st v0 (a r) "new" "p^" path &&
    independentRead stSetting t v0 (left r) "new" "p^" path &&
    !independentRead stSetting t v0 (left r) "old" "p^" path &&
    covered old (a r) v0 && covered finalState (left r) v0 &&
    valueOf finalState v0 "old" == some 7 && valueOf finalState v0 "new" == some 9

-- A clause using both stores must not reuse p's unchanged root
-- version for the unprotected current read. Give the new input only
-- to the current replacement. Its entry leg must still read 7.
def pairedObservation (r : Bool) (actual : Int) : Bool :=
  let st := after r
  let (t, m) := st.valuesFor ["p"] (before r).rootVer
  (m.deref "p").any fun name =>
    let w := (v r).supply [(name, some (.owned (versionOf r [3, actual])))]
    let f := frameOf stSetting t (evalAll stSetting w t) (left r).entry (left r).store (left r).history
    let current := Term.index (deref "p") (lit 1)
    let initial := Term.index (.deref (.entry (n "p"))) (lit 1)
    let s := Stated.rel (.cmp .lt initial current)
    (s.checkedValues stSetting m).any (decideStated setting f) &&
      evalInt setting f (Term.toValues m [] current) == some 9 &&
      evalInt setting f (Term.toValues m [] initial) == some 7

#guard pairedObservation false 9
#guard pairedObservation true 9
#guard !pairedObservation false 7 && !pairedObservation true 7

-- Only the current leg has a source in this request. Installing
-- that input keeps all earlier assignments and requires validity.
#guard [false, true].all fun r =>
  let st := after r
  let f := pointFrame stSetting st (v r) (left r)
  let current := Term.index (deref "p") (lit 1)
  let s := Stated.rel (.cmp .eq current (lit 9))
  let (t, m) := st.valuesFor ["p"] (requests := some s.readUses)
  let w := (v r).supply (m.batch stSetting f)
  let g := frameOf stSetting t (evalAll stSetting w t) f.entry f.now f.history
  let m' := (t.valuesFor ["p"] (requests := some s.readUses)).2
  m.inputs.length == 1 && (m.entryDeref "p").isNone &&
    (m.batch stSetting { f with history := [] }).all (·.2.isNone) &&
    (m.deref "p").any (fun x => !st.has x && t.isVal x &&
      sameHeld (w.own x) (some (.owned (versionOf r [3, 9]))) && (m'.deref "p").any (· != x)) &&
    covered t (left r) w && (s.checkedValues stSetting m).any (decideStated setting g)

-- Agreement with lo does not authorize a second use of this
-- replacement for hi. Both versions of lo still hold 3.
#guard [false, true].all fun r =>
  let start := fieldsAt r
  let finish := { start with store := (start.store.put hi (some (o 9))).getD start.store }
  let w := witness start [("entry p^", pairVersion r)] [("&p", capture r)]
  let lower := fields r (some "lo")
  let select := Term.field (.index (deref "p") (lit 1))
  let s := Stated.rel (.unchanged (select "lo"))
  let (t, m) := lower.valuesFor ["p"] lower.rootVer (some s.readUses)
  let f := frameOf stSetting t (evalAll stSetting w t) finish.entry finish.store finish.history
  m.inputs.isEmpty && covered t finish w &&
    (s.checkedValues stSetting m).any (decideStated setting f) &&
    evalInt setting f (Term.toValues m [] (select "lo")) == some 3 &&
    ((Stated.rel (.unchanged (select "hi"))).checkedValues stSetting m).isNone

-- Forward p after q has changed the second element. Both callee
-- versions now see 9. The outer activation's entry version still has 7.
def forwarded : CallInfo stSetting :=
  let read := Term.index (deref "arg") (lit 1)
  let old := Term.index (.deref (.entry (n "arg"))) (lit 1)
  let post := fun t => ({ route := none, body := .rel (.cmp .eq t (lit 9)) } : Ensures)
  { callee := "look", values := [], refs := [("arg", "&p")],
    ctx := { params := [("arg", T.ref (T.arr u64))] },
    contract := { params := ["arg"], result := "out", requires := [], ensures := [post read, post old] },
    result := "answer", resultTy := u64, site := "forward" }

def forwardOK (r : Bool) : Bool :=
  let t := callContinuation stSetting (after r) forwarded
  let old := v r
  let supply (x : String) :=
    if x == "answer" then some (o 0)
    else if State.has (after r) x then old.own x
    else some (.owned (versionOf r [3, 9]))
  let w := { old with own := supply }
  forwarded.argumentsFormed (after r) && t.sameFormals (after r) &&
    (t.facts.any (·.id == "forward postcondition 0")) &&
    (t.facts.any (·.id == "forward postcondition 1")) &&
    covered t (left r) w

#guard forwardOK false
#guard forwardOK true

-- Entry syntax requires a written parameter. Keep the raw two-version
-- comparison above and also check formation with a read-only contract.
#guard [false, true].all fun r =>
  let current := { forwarded with contract := { forwarded.contract with
    ensures := forwarded.contract.ensures.take 1 } }
  !forwarded.formedIn (after r) && current.formedIn (after r)

/-! ### CallContinuationCovered: the return read sources say nothing of a selection

`CallReadSources` asked of each referent read of a selected return clause
`∃ r e ty, (lookup ∧ lookup ∧ referent ∧ readsTarget) → SelectedSource …`.
Lean reads the implication inside the existential, so any `e` whose type
has no referent satisfies it, whatever the call (`oldSelection_holds`).
The state of `after false` has one target for `&p`, which `readOnly` passes
as `arg` and whose postcondition reads `arg^`. A return frame whose `arg`
holds a reference to the second slot is not the place that target selects:
the old conjunct holds there and the corrected one, which `CallReadSources`
now asks as `ReturnSelectionSource`, does not (`selection_bad`). On the
frame the call actually returns, the corrected one holds
(`selection_returned`), so a real call can give it. -/

def readOnly : CallInfo stSetting :=
  { forwarded with contract := { forwarded.contract with
      ensures := forwarded.contract.ensures.take 1 } }

def returnAt (h : Held) : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "arg" (T.ref (T.arr u64)) h] (entryOf "out" u64 (o 0))
    (left false).store (left false).store [rootOf "arg"]

/-- The selection conjunct `CallReadSources` had, for one read. -/
def oldSelection (st : St) (info : CallInfo stSetting) (v : SValuation)
    (f : RelFrame stSetting.toRelSetting) (u : ReadUse) : Prop :=
  ∀ atEntry, u.selection = some atEntry → ∃ r e ty,
    info.refs.lookup u.root = some r ∧ f.lookup u.root = some e ∧ stSetting.referent e.ty = some ty ∧
    st.readsTarget r = true →
      SelectedSource stSetting st v (if atEntry then f.entry else f.now) r e.held ty

theorem oldSelection_holds (st : St) (info : CallInfo stSetting) (v : SValuation)
    (f : RelFrame stSetting.toRelSetting) (u : ReadUse) : oldSelection st info v f u := by
  intro atEntry _
  refine ⟨"", entryOf "x" u64 (o 0), u64, fun h => ?_⟩
  have h3 : stSetting.referent u64 = some u64 := h.2.2.1
  have hn : stSetting.referent u64 = none := rfl
  rw [hn] at h3
  cases h3

def pTarget : RefTarget := { cond := [], root := "p^", ver := "entry p^", path := [] }

-- The clause reads `arg^` at the exit, `&p` has the one target `pTarget`,
-- which the valuation selects, and it resolves to the frame's reference
-- only where that reference names the whole array.
#guard ((readOnly.returnClauses.map (·.1)).flatMap Stated.readUses).any fun u =>
  u.root == "arg" && u.selection == some false
#guard (after false).readsTarget "&p"
#guard ((after false).targetsOf (after false).nodes.length "&p").length == 1
#guard targetAt stSetting (after false) (v false) (left false).store pTarget (.ref (pl "xs")) (T.arr u64)
#guard !targetAt stSetting (after false) (v false) (left false).store pTarget (.ref (slot 1)) (T.arr u64)

private theorem p_selected :
    ((after false).targetsOf (after false).nodes.length "&p").filter
      (RefTarget.selected (v false) (evalAll stSetting (v false) (after false))) = [pTarget] := rfl

private theorem readOnly_arg : readOnly.refs.lookup "arg" = some "&p" := rfl

theorem selection_bad (u : ReadUse) (hr : u.root = "arg") (hs : u.selection = some false) :
    oldSelection (after false) readOnly (v false) (returnAt (.ref (slot 1))) u ∧
      ¬ ReturnSelectionSource stSetting (after false) readOnly (v false) (returnAt (.ref (slot 1))) u := by
  refine ⟨oldSelection_holds _ _ _ _ _, fun h => ?_⟩
  obtain ⟨e, ty, he, hty, t, hfilt, hat⟩ :=
    h false hs "&p" (by rw [hr]; exact readOnly_arg) rfl
  rw [hr] at he
  have hf : (returnAt (.ref (slot 1))).lookup "arg" =
      some (entryOf "arg" (T.ref (T.arr u64)) (.ref (slot 1))) := rfl
  rw [hf] at he
  cases he
  have hty' : stSetting.referent (T.ref (T.arr u64)) = some (T.arr u64) := rfl
  change stSetting.referent (T.ref (T.arr u64)) = some ty at hty
  rw [hty'] at hty
  cases hty
  rw [p_selected] at hfilt
  cases hfilt
  have hbad : targetAt stSetting (after false) (v false) (left false).store pTarget (.ref (slot 1))
      (T.arr u64) = false := rfl
  change targetAt stSetting (after false) (v false) (left false).store pTarget (.ref (slot 1))
      (T.arr u64) = true at hat
  rw [hbad] at hat
  cases hat

theorem selection_returned (u : ReadUse) (hr : u.root = "arg") (hs : u.selection = some false) :
    ReturnSelectionSource stSetting (after false) readOnly (v false) (returnAt (capture false)) u := by
  intro atEntry hsel r hlook _
  rw [hs] at hsel
  cases hsel
  rw [hr, readOnly_arg] at hlook
  cases hlook
  refine ⟨entryOf "arg" (T.ref (T.arr u64)) (capture false), T.arr u64, ?_, rfl, pTarget, p_selected, rfl⟩
  rw [hr]
  rfl

/-- The frame the call returns gives the whole premise: its one clause is
selected, so all it reads is available. -/
theorem sources_returned :
    CallReadSources stSetting (after false) readOnly (v false) (returnAt (capture false)) := by
  let read := Term.index (deref "arg") (lit 1)
  intro s tag hm u hu
  have hm' : (s, tag) ∈ [((.rel (.cmp .eq read (lit 9)) : Stated), (none : Option String))] := hm
  cases List.mem_singleton.mp hm'
  have hu' : u ∈ [(⟨[], "arg", read, some false⟩ : ReadUse)] := hu
  obtain rfl := List.mem_singleton.mp hu'
  exact ⟨⟨entryOf "arg" (T.ref (T.arr u64)) (capture false), T.arr u64, _, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    selection_returned _ rfl rfl⟩

-- The caller has no node named i. The substituted write uses the
-- argument it evaluated before the call, including for a range.
def setAtInfo : CallInfo stSetting :=
  { callee := "setAt", values := [("i", "position")], refs := [("p", "&p")],
    ctx := { params := [("p", T.ref (T.arr u64)), ("i", u64)], written := ["p"] },
    contract := { params := ["p", "i"], result := "out", requires := [], ensures := [] },
    result := "returned", resultTy := u64, site := "set" }

def indexed (r : Bool) : St :=
  let fs := sig [("p", T.ref (T.arr u64), true)]
  let st := stateAtEntry stSetting { fs with ranges := (fSig r).ranges }
  st.perform (.lit "position" (u 1) u64)
#guard [false, true].all fun r => setAtInfo.formedIn (indexed r)
#guard callWrites stSetting setAtInfo == [("&p", { path := [.index "position"] })]
#guard [false, true].all fun r =>
  let st := indexed r
  let out := callContinuation stSetting st setAtInfo
  let w := (v r).supply [("returned", some (o 0)), ("set write 0#0", some (.owned (versionOf r [3, 9])))]
  out.WellFormed && out.sameFormals st &&
    sameHeld (contentIn (evalAll stSetting w out) "set write 0?0") (some (.owned (versionOf r [3, 9])))

-- An arrival records what a call wrote through a reference to one place, and
-- through one to a run of elements. Without the record the call is not usable.
def setAtUnformed (r : Bool) (recorded : Bool := true) : List (SPt × String) :=
  let src : SourcePt := { fn := "caller", pos := [0] }
  let dst : SourcePt := { fn := "caller", pos := [1] }
  let written := (setAtInfo.writeName 0, "&p")
  let edge : Arrive stSetting :=
    { src := src, choice := none, result := some setAtInfo.result,
      writes := if recorded then [written] else [] }
  let c : SrcCode stSetting :=
    { table := [(SPt.of dst, .continuation (SPt.of src) [] setAtInfo [])], nexts := [], order := [SPt.of dst],
      arrivals := [((src, dst), [edge])] }
  unformedCalls c [(SPt.of src, indexed r)]
#guard [false, true].all fun r => setAtUnformed r == []
#guard [false, true].all fun r => setAtUnformed r false == [({ fn := "caller", pos := [0] }, "setAt")]

-- Install the inputs from the actual return frame. The two legs
-- use two distinct names even when the callee did not write.
#guard [false, true].all fun r =>
  let st := after r
  let s := (left r).store
  let f := returnFrame stSetting [entryOf "arg" (T.ref (T.arr u64)) (capture r)]
    (entryOf "out" u64 (o 0)) s s [rootOf "arg"]
  let m := (callReadMap stSetting st forwarded).2
  let batch := m.batch stSetting f
  let w := (v r).supply (("answer", some (o 0)) :: batch)
  let t := callContinuation stSetting st forwarded
  batch.length == 2 && decide (batch.map Prod.fst).Nodup &&
    batch.all (fun (x, h) => !st.has x && sameHeld h (some (.owned (versionOf r [3, 9])))) &&
    (m.batch stSetting { f with history := [] }).all (·.2.isNone) &&
    sameHeld (contentIn (evalAll stSetting w t) "entry p^") (some (.owned (versionOf r [3, 7]))) &&
    t.WellFormed && covered t (left r) w

-- A formed call with both legs. The actual write stores 9 again.
-- The caller's entry is still [3,7], both callee stores are [3,9].
#guard [false, true].all fun r =>
  let st := (after r).perform (.lit "position" (u 1) u64)
  let post (t : Term) : Ensures :=
    { route := none, body := .rel (.cmp .eq (.index (.deref t) (lit 1)) (lit 9)) }
  let info := { setAtInfo with contract := { setAtInfo.contract with
    ensures := [post (n "p"), post (.entry (n "p"))] } }
  let s := (left r).store
  let f := returnFrame stSetting [entryOf "p" (T.ref (T.arr u64)) (capture r), entryOf "i" u64 (o 1)]
    (entryOf "out" u64 (o 0)) s s [rootOf "p"]
  let batch := (callReadMap stSetting st info).2.batch stSetting f
  let w := (v r).supply (("returned", some (o 0)) :: ("set write 0#0", some (.owned (versionOf r [3, 9]))) :: batch)
  let out := callContinuation stSetting st info
  info.formedIn st && batch.length == 2 && decide (batch.map Prod.fst).Nodup &&
    (out.facts.filter (·.source == .call)).length == 2 &&
    out.WellFormed && covered out (left r) w

-- A missing index parameter cannot silently drop the write. An
-- alias must identify the older evaluated argument in both paths.
#guard [false, true].all fun r =>
  let st := indexed r
  let missing :=
    { setAtInfo with
      values := [("j", "position")]
      ctx := { setAtInfo.ctx with params := [("p", T.ref (T.arr u64)), ("j", u64)] }
      contract := { setAtInfo.contract with params := ["p", "j"] } }
  let aliased := { setAtInfo with values := [("i", "offset")] }
  let src := st.alias "offset" "position"
  let t := callContinuation stSetting src aliased
  let w := (v r).supply [("returned", some (o 0)), ("set write 0#0", some (.owned (versionOf r [3, 9])))]
  !missing.formedIn st && aliased.formedIn src && t.WellFormed &&
    sameHeld (contentIn (evalAll stSetting w t) "set write 0?0") (some (.owned (versionOf r [3, 9])))

-- The only attributed write is to the second slot through q. Check
-- the actual transfer, including the store update and the frame.
#guard [false, true].all fun r =>
  let st := before r
  attributedWrite st (a r) "q^" (slot 1) &&
    !attributedWrite st (a r) "q^" (slot 0) &&
    !attributedWrite st (a r) "p^" (slot 1)

private theorem frame_kept (r : Bool) : (a r).sameBut (left r) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro x ty k hx
  rfl

example (r : Bool) : ActTaken stSetting (before r) (v r) (a r) (left r) act := by
  refine ⟨{ cond := [], root := "q^", ver := "entry q^", path := [] }, slot 1, some (o 9),
    ?_, rfl, ?_, ?_, ?_, ?_, put_second r, frame_kept r, ?_, ?_, ?_, ?_, ?resolves, ?leaves⟩
  case leaves =>
    intro g eq
    obtain rfl := Option.some.inj eq
    exact ⟨u64, by cases r <;> rfl, by decide +kernel⟩
  case resolves =>
    intro none_ h t ty content type referent
    cases r <;> first
      | exact absurd (congrArg List.length none_) (by decide +kernel)
      | (obtain rfl : Held.ref (slot 1) = h := Option.some.inj (show some (Held.ref (slot 1)) = some h from content)
         obtain rfl : T.ref u64 = t := Option.some.inj (show some (T.ref u64) = some t from type)
         obtain rfl : u64 = ty := Option.some.inj (show some u64 = some ty from referent)
         exact ⟨{ cond := [], root := "q^", ver := "entry q^", path := [] }, rfl, rfl⟩)
  · cases r <;> exact List.mem_cons_self
  all_goals cases r <;> first | rfl | exact ⟨rfl, rfl⟩

-- Realize the very same physical change as a nested call. Its only
-- effect is the second reference's whole target.
def nested : CallInfo stSetting :=
  { callee := "setSecond", contract := (fSig false).contract, values := [],
    refs := [("p", "&p"), ("q", "&q")],
    ctx := { params := [("p", T.ref (T.arr u64)), ("q", T.ref u64)], written := ["q"] },
    result := "answer", resultTy := u64, site := "inner" }

def nestedArgs (r : Bool) :=
  [entryOf "p" (T.ref (T.arr u64)) (capture r), entryOf "q" (T.ref u64) (.ref (slot 1))]

def qTarget : RefTarget := { cond := [], root := "q^", ver := "entry q^", path := [] }

#guard [false, true].all fun r =>
  let st := before r
  let out := callContinuation stSetting st nested
  let w := (v r).supply [("inner write 0#0", some (o 9)), ("answer", some (o 0))]
  nested.formedIn st && callCompared stSetting st nested (v r) (a r).store (nestedArgs r) &&
    out.sameFormals st && out.WellFormed && covered out (left r) w &&
    out.rootVer "p^" == some "entry p^" && out.rootVer "q^" == some "inner write 0?0"

#guard
  let s := (a false).store
  let wrong := s.setRoot (rootOf "xs")
    (some (.owned (.agg false 1 (Parts.ofList [some (u 2), some (u 2), some (u 0), some (projV [3, 9])]))))
  sameHeld (wrong.get? (slot 0)) (s.get? (slot 0)) &&
    sameHeld (wrong.get? (slot 1)) (some (o 9)) &&
    !ancestorsKept [("q^", slot 1)] s wrong ("q^", slot 1) &&
    ancestorsKept [("q^", slot 1)] s (left false).store ("q^", slot 1)

example (r : Bool) :
    CallReturned stSetting (before r) nested (v r) (a r) (left r) (nestedArgs r)
      (entryOf "result" u64 (o 0)) := by
  refine ⟨frame_kept r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ => ?_, rfl, rfl⟩
  · cases r <;> rfl
  · intro p hp
    apply StateProof.get?_put_apart (put_second r)
    have hn : ¬ (slot 1).overlaps p := by
      refine hp ("&q", { path := [] }) ?_ qTarget ?_ ?_ [slot 1] ?_ (slot 1) (List.mem_singleton_self _)
      all_goals cases r <;> first | exact List.mem_cons_self | rfl
    cases he : (slot 1).overlaps p with
    | false => rfl
    | true => exact (hn he).elim
  · intro w hw
    have hw' : w ∈ [(("&q", { path := [] }) : String × RowRegion)] := by
      cases r <;> exact hw
    obtain rfl := List.mem_singleton.mp hw'
    refine ⟨qTarget, [slot 1], ?_, ?_, ?_⟩
    · cases r <;> rfl
    · cases r <;> rfl
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases r <;> rfl
  · cases r <;> rfl
  · intro s tag h
    exact False.elim (List.not_mem_nil h)
  · cases r <;> rfl
  · cases r <;> rfl

/-! ### The two statements piece 9 composes, on real-shaped calls

`CallWritesCovered` (piece 9a) and `CallReadMapAgrees` (piece 9b) are
premises of `callContinuationCovered_of`. Their computable conclusions are
checked here on `nested`, which writes through `q` at the site `inner`, and
on `readOnly`, which writes nothing and whose postcondition reads `arg^`.
Each check has a control: a wrong value of the new input is rejected.
`ReadMapAgrees` quantifies over the clause's read uses and their
selections, so it is not decided whole; the check compares what the
mapped clause reads in the frame of values with what the clause reads in
the return frame. -/

-- 9a: the state after the writes covers the returned arrival under a
-- valuation that keeps every input before the call, and each node the
-- writes add is named with the call's site.
def writtenCovered (r : Bool) (written : Held) : Bool :=
  let st := before r
  let t := callWritten stSetting st nested
  let w := (v r).supply [("inner write 0#0", some written)]
  covered t (left r) w &&
    t.nodes.all (fun n => st.has n.name || n.name.startsWith "inner ") &&
    t.nodes.any (fun n => !st.has n.name)

#guard writtenCovered false (o 9) && writtenCovered true (o 9)
#guard !writtenCovered false (o 7) && !writtenCovered true (o 7)

-- 9b on `nested`: the reads' state covers the returned arrival once the
-- result and the frame's batch are supplied, and the result holds the
-- returned value. A wrong written input is not covered, and a wrong
-- result input does not give the returned value.
def nestedReads (r : Bool) (written returned : Held) : Bool × Bool :=
  let (s, m) := callReadMap stSetting (before r) nested
  let f := returnFrame stSetting (nestedArgs r) (entryOf "out" u64 (o 0))
    (a r).store (left r).store (left r).history
  let w := (v r).supply [("inner write 0#0", some written)]
  let w' := w.supply (("answer", some returned) :: m.batch stSetting f)
  let g := frameOf stSetting s (evalAll stSetting w' s) (left r).entry (left r).store (left r).history
  (covered s (left r) w',
    sameHeld (contentIn (evalAll stSetting w' s) "answer") (some (o 0)) &&
      (g.lookup "answer").any (fun e => sameHeld (some e.held) (some (o 0))))

#guard [false, true].all fun r => nestedReads r (o 9) (o 0) == (true, true)
#guard [false, true].all fun r => !(nestedReads r (o 7) (o 0)).1 && !(nestedReads r (o 9) (o 3)).2

-- 9b on `readOnly`: the clause's exit read `arg^[1]` reads 9 in the return
-- frame, and its mapped read reads 9 in the frame of values when the
-- input comes from that return frame. Giving the input the entry value
-- [3, 7] instead makes the two frames disagree, and a return frame whose
-- `arg` is the second slot does not read 9 at all.
def exitRead : Term := .index (deref "arg") (lit 1)

def readOnlyReads (f : RelFrame stSetting.toRelSetting) (input : Option (List Int)) :
    Bool × Option Int × Option Int :=
  let (s, m) := callReadMap stSetting (after false) readOnly
  let batch := (m.batch stSetting f).map fun (x, h) =>
    match input with
    | some xs => (x, some (.owned (versionOf false xs)))
    | none => (x, h)
  let w := (v false).supply (("answer", some (o 0)) :: batch)
  let g := frameOf stSetting s (evalAll stSetting w s) (left false).entry (left false).store f.history
  (covered s (left false) w, evalInt setting f exitRead, evalInt setting g (Term.toValues m [] exitRead))

#guard readOnlyReads (returnAt (capture false)) none == (true, some 9, some 9)
#guard (readOnlyReads (returnAt (capture false)) (some [3, 7])).2 == (some 9, some 7)
#guard (readOnlyReads (returnAt (.ref (slot 1))) none).2.1 != some 9

-- EFF-5 compares even an entry read with the other argument's
-- write. A position depending on the result ranges over the array.
def competing (r : Bool) (idx : Term) (initial : Bool := false) : Bool :=
  let fs := fSig r
  let p := if initial then Term.deref (.entry (n "p")) else deref "p"
  let e : Ensures := { route := none, body := .rel (.cmp .le (lit 0) (.index p idx)) }
  let fs := { fs with contract := { fs.contract with ensures := [e] } }
  comparedApart stSetting fs (a r).store (entryFrame stSetting fs (a r)).roots

#guard [false, true].all fun r =>
  let fs := fSig r
  let compare := fun vs => comparedApart stSetting fs (a r).store (entryFrame stSetting fs (a r)).roots vs
  compare [] && competing r (lit 0) && !competing r (lit 1) &&
    !competing r (lit 1) true && !competing r (n "result") &&
    compare [{ argument := "copy", place := slot 0, writes := false }] &&
    !compare [{ argument := "copy", place := slot 1, writes := false }] &&
    !compare [{ argument := "move", place := pl "xs", writes := true }]

#guard
  let i : RowRegion := { path := [.index "i"] }
  let j : RowRegion := { path := [.index "j"] }
  let last : RowRegion := { path := [], selection := .window "last" }
  let free : RowRegion := { path := [], selection := .window "free" }
  let write : ComparedPart :=
    { argument := "p", place := slot 1, writes := true, declared := some i }
  let read := { write with writes := false }
  write.compatible read && !write.compatible { read with declared := some j } &&
    write.compatible { read with declared := some last } &&
    !write.compatible { read with declared := some free } &&
    !write.compatible { read with argument := "q" }

-- A selector gets one post-call input. Give it a deliberately
-- different first slot. Only [1,2) belongs to the declared write.
def setSliceInfo : CallInfo stSetting :=
  { setAtInfo with
    callee := "setSlice"
    values := [("i", "position"), ("j", "stop")]
    ctx := { setAtInfo.ctx with params := [("p", T.ref (T.arr u64)), ("i", u64), ("j", u64)] }
    contract := { setAtInfo.contract with params := ["p", "i", "j"] } }

#guard [false, true].all fun r =>
  let st := (indexed r).perform (.lit "stop" (u 2) u64)
  let info := setSliceInfo
  let out := callContinuation stSetting st info
  let w := (v r).supply [("returned", some (o 0)), ("set write 0#0", some (.owned (versionOf r [88, 9])))]
  let ps := [entryOf "p" (T.ref (T.arr u64)) (capture r), entryOf "i" u64 (o 1), entryOf "j" u64 (o 2)]
  let row : RowRegion := { path := [], selection := .interval "position" "stop" }
  info.formedIn st && callWrites stSetting info == [("&p", row)] &&
    callCompared stSetting st info (v r) (a r).store ps &&
    (st.singleTarget "&p").any (fun t =>
      rowPlaces stSetting st (v r) (a r).store "&p" t row == some [slot 1]) &&
    out.WellFormed && out.sameFormals st &&
    sameHeld (contentIn (evalAll stSetting w out) "set write 0?0") (some (.owned (versionOf r [3, 9])))

end OverlappingActuals

/-! ## CallExtends: a call passes an alias of a range reference

A read of a whole version that holds a written value gives that value a
second name, an alias, so the reference a call passes may be one. Here
`other` is an alias of `chosen`, a range reference whose one target is
guarded by an input of the join `J`, and the postcondition reads only the
range's length. `callReadMap` reads through the value the passed name stands
for (`State.canon`), so each of the two calls keeps the postcondition and
maps `arg^` to a value of the state. Given the alias itself, which is no
node, the guard of the selection found no type and the postcondition was
lost, and without the guard the map gave `arg^` the alias. -/

namespace AliasedCallRange

open OverlappingActuals

def lengthCall (ref : String) : CallInfo stSetting :=
  { forwarded with
    refs := [("arg", ref)]
    contract := { forwarded.contract with
      ensures := [{ route := none, body := .rel (.cmp .le (lit 0) (.measure (deref "arg") "len")) }] } }

/-- The state with a second name for a copy of the capture `&p`, each target
under the condition `c`. -/
def passing (c : Cond) : St :=
  let st := after true
  let ts := (st.targetsOf st.nodes.length "&p").map fun t => { t with cond := c }
  (st.addNode "chosen" (.val (.ref ts)) (T.ref (T.arr u64))).alias "other" "chosen"

def guarded : St := passing [⟨"J", 0⟩]
def plain : St := passing []

def keepsPost (st : St) (ref : String) : Bool :=
  (callContinuation stSetting st (lengthCall ref)).facts.any (·.id == "forward postcondition 0")

def derefNamesValue (st : St) (ref : String) : Bool :=
  let (t, m) := callReadMap stSetting st (lengthCall ref)
  (m.deref "arg").any t.isVal

#guard guarded.WellFormed && plain.WellFormed
#guard ["chosen", "other"].all fun ref =>
  (lengthCall ref).formedIn guarded && (lengthCall ref).formedIn plain
#guard keepsPost guarded "chosen" && keepsPost plain "chosen" && keepsPost plain "other"
#guard derefNamesValue plain "chosen"
#guard keepsPost guarded "other"
#guard derefNamesValue plain "other"

end AliasedCallRange

/-! ## CallReadMapAgrees: the reads of a call's continuation

Instances against `CallReadMapAgrees` as item 902 stated it. In each the
state before the call is well formed and covers its arrival, the call is
formed, and the conclusion failed. Each section asserts what the correction
gives there. -/

namespace ReturnReads

/-- A clause with a read the map leaves without a value is not rewritten. -/
theorem unread_unchecked {σ : StateSetting} {m : ReadMap} {s : Stated} {avoid : List String}
    (h : (s.readUses.all fun u => (u.mapped m).isSome ||
      (u.selection.isNone && !m.shadowed u.root && (σ.constant u.root).isSome)) = false) :
    s.checkedValues σ m avoid = none := by
  unfold Stated.checkedValues
  rw [h]
  cases s.scoped <;> rfl

def usesOf {σ : StateSetting} (info : CallInfo σ) : List ReadUse :=
  info.returnClauses.flatMap fun p => p.1.readUses

/-- A callee that writes nothing and reads its one reference parameter `q`. -/
def look (ref : String) (ty : T) (posts : List Ensures) (resultTy : T := u64) : CallInfo cx :=
  { callee := "look", values := [], refs := [("q", ref)], ctx := { params := [("q", T.ref ty)] },
    contract := { params := ["q"], result := "out", requires := [], ensures := posts },
    result := "answer", resultTy, site := "look" }

/-! ### A reference two arms of a branch gave

`r` names `s` or `t` by the arm taken, and `look` states `q^.lo == 1` of the
one it is passed. The branch's input chooses the path at the arrival, so the
continuation has the clause as a fact of the value read there. -/

namespace JoinedReference

def before : St := StateProbe.S2.joined.applyAll [.read "vr" "r" []]
def clause : Stated := .rel (.cmp .eq (.field (deref "q") "lo") (lit 1))
def info : CallInfo stSetting :=
  { callee := "look", values := [], refs := [("q", "vr")], ctx := { params := [("q", T.ref T.pair)] },
    contract := { params := ["q"], result := "out", requires := [], ensures := [{ route := none, body := clause }] },
    result := "answer", resultTy := u64, site := "look" }
def a : ArrivalAt stSetting :=
  { arrive [("x", o 5), ("y", o 9), ("s", .owned (pairV 1 0 0)), ("t", .owned (pairV 1 0 0)), ("r", .ref (pl "s"))]
      [("J", 0)] with history := [rootOf "r"] }
def v (own : List (String × Held) := []) : SValuation := witness a [("entry x", u 5), ("entry y", u 9)] own
def frame : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [{ entryOf "q" (T.ref T.pair) (.ref (pl "s")) with root := rootOf "r" }]
    (entryOf "out" u64 (o 0)) a.store a.store a.history

#guard before.WellFormed && info.formedIn before && covered before a (v)
#guard (before.targetsOf before.nodes.length "vr").length == 2
#guard info.contract.ensures.all fun e => decideStated stSetting.toRelSetting frame e.body
def after := callContinuation stSetting before info
def reads := (callReadMap stSetting before info).2
def answered := (v [("answer", o 0)]).supply (reads.batch stSetting frame)
#guard (usesOf info).all fun u => u.selection == none || (u.mapped reads).isSome
#guard after.facts.any (·.id == "look postcondition 0") && covered after a answered
-- The fact is of the value read, which is that of `s`: one that says 2 of it
-- does not hold.
#guard reads.inputs.isEmpty && !covered (callContinuation stSetting before
  { info with contract := { info.contract with
      ensures := [{ route := none, body := .rel (.cmp .eq (.field (deref "q") "lo") (lit 2)) }] } }) a answered

end JoinedReference

/-! ### A route the result does not select

The postcondition of `Branch` reads `q^`, and the call returns a `Jump`. The
map reads `q^` for it, with its type's facts, while the statement's premises
gave the read a source only where the route is selected: here `q^` holds
nothing, and no valuation covers the arrival. The premise held there
(`old_sourced`), and now asks of every clause that what it reads is
available (`not_sourced`). A real return gives that whichever variant the
result holds: in `arrInfo` the clause reads the element of `q^` at the
payload field, which a `Jump` does not have (`not_branch`), and the premise
holds (`sourced`). -/

namespace UnselectedRoute

def rt : Route := { result := none, variant := "Branch", binds := [{ field := "t", bound := "bt" }] }
def post : Ensures := { route := some rt, body := .rel (.cmp .le (deref "q") (n "bt")) }
def info : CallInfo cx := look "rs" u64 [post] T.insn
def held : Cx := ({} : Cx).applyAll
  [.lit "S" (u 3) u64, .declare "s" "s" "S" "s0", .form "rs" "s" [] (T.ref u64) none]
def before : Cx := held.applyAll [.write "s" [] .consumed "s1"]
def a : ArrivalAt cx := { arriveCx [("z", o 0)] with history := [rootOf "rs"] }
def aHeld : ArrivalAt cx := { arriveCx [("s", o 3)] with history := [rootOf "rs"] }
def after : Cx := callContinuation cx before info
def frame : RelFrame cx.toRelSetting :=
  returnFrame cx [{ entryOf "q" (T.ref u64) (.ref (pl "s")) with root := rootOf "rs" }]
    (entryOf "out" T.insn (.owned (jump 4))) a.store a.store a.history

#guard before.WellFormed && info.formedIn before && covers before a (val a [])
#guard (evalRel cx.toRelSetting frame (.isV (n "out") false "Branch")) == some false
#guard !contentBad after a (val a [] [("answer", .owned (jump 4))])
#guard factBad after a (val a [] [("answer", .owned (jump 4))])
-- The control: with `s` holding 3 the same return is covered.
#guard covers held aHeld (val aHeld [])
#guard covers (callContinuation cx held info) aHeld (val aHeld [] [("answer", .owned (jump 4))])

/-- The read `q^` a clause makes, `whole` the term it stands in. -/
def referentRead (whole : Term) : ReadUse := ⟨[], "q", whole, some false⟩

/-- The premise as it was, which asked only of the clauses the route selects. -/
def OldSources (st : Cx) (info : CallInfo cx) (v : SValuation) (f : RelFrame cx.toRelSetting) : Prop :=
  ∀ s tag, (s, tag) ∈ info.returnClauses →
    (∀ variant ∈ tag, evalRel cx.toRelSetting f (.isV (.name info.contract.result) false variant) = some true) →
    ∀ u ∈ s.readUses, u.available cx f ∧ ReturnSelectionSource cx st info v f u

theorem old_sourced : OldSources before info (val a []) frame := by
  intro s tag hm hv
  have hm' : (s, tag) ∈ [((post.atResult "out").1, some "Branch")] := hm
  cases List.mem_singleton.mp hm'
  have hb : evalRel cx.toRelSetting frame (.isV (n "out") false "Branch") = some false := rfl
  have h := hb.symm.trans (hv "Branch" (Option.mem_def.mpr rfl))
  cases h

theorem not_sourced : ¬ CallReadSources cx before info (val a []) frame := by
  intro h
  have hs : ((post.atResult "out").1, some "Branch") ∈ info.returnClauses := List.mem_cons_self
  have hu : referentRead (deref "q") ∈ (post.atResult "out").1.readUses := List.mem_cons_self
  obtain ⟨e, ty, w, he, _, _, hw, _⟩ := (h _ _ hs _ hu).1
  have he' : some { entryOf "q" (T.ref u64) (.ref (pl "s")) with root := rootOf "rs" } = some e := he
  cases he'
  have hw' : (none : Option Owned) = some w := hw
  cases hw'

def arrPost : Ensures :=
  { route := some rt, body := .rel (.cmp .le (.index (deref "q") (n "bt")) (lit 9)) }
def arrInfo : CallInfo cx := look "rs" (T.arr u64) [arrPost] T.insn
def arrHeld : Cx := ({} : Cx).applyAll
  [.lit "S" (arrV [3, 7]) (T.arr u64), .declare "s" "s" "S" "s0", .form "rs" "s" [] (T.ref (T.arr u64)) none]
def arrA : ArrivalAt cx := { arriveCx [("s", .owned (arrV [3, 7]))] with history := [rootOf "rs"] }
def arrArg : RootEntry cx.toRelSetting :=
  { entryOf "q" (T.ref (T.arr u64)) (.ref (pl "s")) with root := rootOf "rs" }
def arrFrame : RelFrame cx.toRelSetting :=
  returnFrame cx [arrArg] (entryOf "out" T.insn (.owned (jump 4))) arrA.store arrA.store arrA.history
def sTarget : RefTarget := { cond := [], root := "s", ver := "s0", path := [] }
/-- The payload field the clause reads as its subscript. -/
def subscript : Term := .payload (n "out") "Branch" "t"

#guard arrHeld.WellFormed && arrInfo.formedIn arrHeld && covers arrHeld arrA (val arrA [])
#guard covers (callContinuation cx arrHeld arrInfo) arrA (val arrA [] [("answer", .owned (jump 4))])

private theorem not_branch :
    evalRel cx.toRelSetting arrFrame (.isV (n "out") false "Branch") = some false := rfl

theorem sourced : CallReadSources cx arrHeld arrInfo (val arrA []) arrFrame := by
  intro s tag hm u hu
  have hm' : (s, tag) ∈ [((arrPost.atResult "out").1, some "Branch")] := hm
  cases List.mem_singleton.mp hm'
  have hu' : u ∈ [referentRead (.index (deref "q") subscript), (⟨[], "out", subscript, none⟩ : ReadUse)] := hu
  rcases List.mem_cons.mp hu' with rfl | hu'
  · refine ⟨⟨arrArg, T.arr u64, arrV [3, 7], rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro atEntry hsel r hr _
    cases hsel
    have hr' : some "rs" = some r := hr
    cases hr'
    exact ⟨arrArg, T.arr u64, rfl, rfl, sTarget, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hu'
    refine ⟨⟨rfl, fun e he _ => ?_⟩, fun _ hsel => nomatch hsel⟩
    have he' : some (entryOf "out" T.insn (.owned (jump 4))) = some e := he
    cases he'
    exact ⟨_, rfl⟩

end UnselectedRoute

/-! ### A constant the activation's entry store lacks

The return's frame reads the store before the call as its entry store, and
the state's frame the activation's. A clause that reads a named constant
needs the two to agree at it, which no premise gave. A return's premises now
do (`not_returned`). -/

namespace ConstantAtEntry

def info : CallInfo cx :=
  { callee := "k", values := [], result := "answer", resultTy := u64, site := "call k",
    ctx := { consts := ["N"] },
    contract := { params := [], result := "out", requires := [],
                  ensures := [{ route := none, body := .rel (.cmp .le (n "out") (n "N")) }] } }
def a : ArrivalAt cx := { arriveCx [] with store := { roots := [(.constant "N", .owned (u 8))] } }
def frame : RelFrame cx.toRelSetting := returnFrame cx [] (entryOf "out" u64 (o 0)) a.store a.store a.history

#guard info.formedIn ({} : Cx) && covers {} a (val a [])
#guard (usesOf info).any fun u =>
  u.root == "N" && u.selection == none && (u.mapped (callReadMap cx {} info).2).isNone
#guard !sameHeld (frame.entry.get? ⟨.constant "N", []⟩) (a.entry.get? ⟨.constant "N", []⟩)

theorem not_returned :
    ¬ CallReturned cx ({} : Cx) info (val a []) a a [] (entryOf "out" u64 (o 0)) := by
  intro h
  have hk : ConstantsKept cx.toRelSetting a.entry a.store := h.2.2.2.2.2.2.2.2.1
  have hn := hk "N" _ _ rfl
  have hn' : (none : Option Held) = some (.owned (u 8)) := hn
  cases hn'

end ConstantAtEntry

/-! ### A type invariant of what a written range selects

`InvariantsAtReturn` bound the invariant's binder to the range itself, where
the clause reads neither an element nor a length, so no return met it, and
the map gave the binder the values of its elements, or, where the invariant
reads only the length, the range's own name, whose type has no length. The
invariant is now read as a postcondition over the parameter's referent, in
both places. -/

namespace RangeInvariantAtReturn

def settingOf (clause : Stated) : StateSetting :=
  { cx with
    toRelSetting := { RelProbe.setting with carries := fun (t : T) => if t == T.arr u64 then ["held"] else [] }
    carriedClause := fun _ => ("w", clause) }

def element : Stated := .rel (.cmp .le (lit 1) (.index (n "w") (lit 0)))
def extent : Stated := .rel (.cmp .le (lit 2) (len (n "w")))

def slot (i : Nat) : Place := (pl "xs").below [Layout.slots, i]
def range : Held := .range (pl "xs").run [slot 0, slot 1]

def sigI (s : Stated) : EntrySig (settingOf s) :=
  { fn := "f", params := [("p", T.ref (T.arr u64), true)], ranges := [("p", .contiguous)], ctx := {},
    contract := { params := ["p"], result := "result", requires := [], ensures := [] } }
def before (s : Stated) : State (settingOf s) := stateAtEntry (settingOf s) (sigI s)
def info (s : Stated) : CallInfo (settingOf s) :=
  { callee := "touch", values := [], refs := [("q", "&p")],
    ctx := { params := [("q", T.ref (T.arr u64))], written := ["q"] },
    contract := { params := ["q"], result := "out", requires := [], ensures := [] },
    result := "answer", resultTy := u64, site := "touch" }
def a (s : Stated) : ArrivalAt (settingOf s) :=
  { store := storeOf [("p", range), ("xs", .owned (arrV [3, 7]))],
    entry := storeOf [("p", range), ("xs", .owned (arrV [3, 7]))], history := [rootOf "p"],
    place := fun r => some (if r == "p^" then pl "xs" else pl r), took := fun _ => none }
def v (s : Stated) (own : List (String × Option Held) := []) : SValuation :=
  ({ base := fun x => if x == "entry p^" then some (projV [3, 7]) else none,
     own := fun x => if x == "&p" then some range else none,
     took := (a s).took, place := (a s).place } : SValuation).supply own
def frame (s : Stated) : RelFrame (settingOf s).toRelSetting :=
  returnFrame (settingOf s) [{ name := "q", root := rootOf "p", held := range, ty := T.ref (T.arr u64) }]
    { name := "out", root := rootOf "out", held := o 0, ty := u64 } (a s).store (a s).store (a s).history
/-- The invariant over what `q` refers to, which `InvariantsAtReturn` asks
of the return's frame. -/
def overReferent (s : Stated) : Stated := s.substMany [("w", deref "q")]
def premise (s : Stated) : Bool := decideStated (settingOf s).toRelSetting (frame s) (overReferent s)
def problemsAfter (s : Stated) : List String :=
  let batch := (callReadMap (settingOf s) (before s) (info s)).2.batch (settingOf s) (frame s)
  (checkCovers (settingOf s) (callContinuation (settingOf s) (before s) (info s)) (a s)
    (v s (("answer", some (o 0)) :: batch)) (fun _ => "")).problems

#guard [element, extent].all fun s => (before s).WellFormed && (info s).formedIn (before s) &&
  (checkCovers (settingOf s) (before s) (a s) (v s) (fun _ => "")).problems.isEmpty
#guard [element, extent].all fun s => (invariantPositions (settingOf s).toRelSetting (info s).ctx).any
  fun (x, _, k) => x == "q" && k == .postcondition
#guard premise element && premise extent
#guard [element, extent].all fun s =>
  (callContinuation (settingOf s) (before s) (info s)).facts.any (·.id == "touch invariant 0")
#guard (problemsAfter element).isEmpty && (problemsAfter extent).isEmpty

theorem invariant_returned : InvariantsAtReturn (settingOf extent) (info extent) (frame extent) := by
  intro s hs
  have hs' : s ∈ [overReferent extent] := hs
  obtain rfl := List.mem_singleton.mp hs'
  have ht : premise extent = true := rfl
  exact decideStated_holds ht

-- The control: a range of one element does not meet the bound of two.
#guard !decideStated (settingOf extent).toRelSetting
  { frame extent with
    roots := [{ name := "q", root := rootOf "p", held := .range (pl "xs").run [slot 0], ty := T.ref (T.arr u64) }] }
  (overReferent extent)

/-- The invariant `extent` 819 times over: 4094 expression nodes, which its
type's declaration admits, and 4913 with `q^` in place of the binder, more
than a relation as written may have. -/
def long : Stated :=
  let r : Rel := .cmp .le (lit 2) (len (n "w"))
  .rel ((List.replicate 818 r).foldr (.truth2 .band) r)

-- The size as written decides formation, so the call's return gives the
-- invariant and the continuation adds it.
#guard (before long).WellFormed && (info long).formedIn (before long) &&
  (statedFailure (settingOf long).toRelSetting (info long).returnCtx .postcondition (overReferent long)).isSome
#guard premise long
#guard (info long).carriedPosts.length == 1
#guard (callContinuation (settingOf long) (before long) (info long)).facts.any (·.id == "touch invariant 0")
#guard (problemsAfter long).isEmpty

end RangeInvariantAtReturn

/-! ### A loop's paths of both kinds

A header's summary lists a whole array and a range as the paths of one
reference. The map took its observation for a whole value, and gave no
length, while the reference the frame holds is a range. It now gives such a
reference no value, and the continuation adds no fact of the clause. -/

namespace MixedPaths

def slot (i : Nat) : Place := (pl "ys").below [Layout.slots, i]
def range : Held := .range (pl "ys").run [slot 0]
def base : Cx := ({} : Cx).applyAll
  [.lit "X" (arrV [3, 7]) (T.arr u64), .declare "xs" "xs" "X" "xs0",
   .lit "Y" (arrV [3, 7]) (T.arr u64), .declare "ys" "ys" "Y" "ys0",
   .lit "lo" (u 0) u64, .lit "hi" (u 1) u64, .own "c1" (T.ref (T.arr u64)), .own "c2" (T.ref (T.arr u64))]
def targets : List RefTarget :=
  [{ cond := [], root := "xs", ver := "xs0", path := [], choice := some "c1" },
   { cond := [], root := "ys", ver := "ys0", path := [], choice := some "c2",
     capture := .interval .contiguous "lo" "hi" none }]
def before : Cx := base.addNode "r" (.val (.summary targets)) (T.ref (T.arr u64))
def clause : Stated := .rel (.cmp .le (.index (deref "q") (lit 0)) (lit 9))
def info : CallInfo cx := look "r" (T.arr u64) [{ route := none, body := clause }]
def a : ArrivalAt cx :=
  { arriveCx [("xs", .owned (arrV [3, 7])), ("ys", .owned (arrV [3, 7]))] with history := [rootOf "r"] }
def v : SValuation := val a [] [("r", range), ("c2", range)]
def frame : RelFrame cx.toRelSetting :=
  returnFrame cx [{ entryOf "q" (T.ref (T.arr u64)) range with root := rootOf "r" }] (entryOf "out" u64 (o 0)) a.store a.store a.history

#guard before.WellFormed && info.formedIn before && covers before a v
#guard ((before.targetsOf before.nodes.length "r").filter (RefTarget.selected v (evalAll cx v before))).map (·.root)
  == ["ys"]
#guard targets.any fun t => targetAt cx before v a.store t range (T.arr u64)
#guard info.contract.ensures.all fun e => decideStated cx.toRelSetting frame e.body
#guard !before.readsTarget "r"
#guard
  let m := (callReadMap cx before info).2
  (usesOf info).all fun u => u.selection == none || (u.mapped m).isNone
#guard
  let t := callContinuation cx before info
  !t.facts.any (·.id == "look postcondition 0") && covers t a (val a [] [("r", range), ("c2", range), ("answer", o 0)])

/-- What the statement asks of the call's clauses holds here, whatever the
frame of the state's values. -/
theorem clauses_agree (g : RelFrame cx.toRelSetting) : ∀ c ∈ info.returnClauses,
    ReturnClauseAgrees cx (callReadMap cx before info).2 frame g "out" c := by
  intro c hc
  have hc' : c ∈ [(clause, (none : Option String))] := hc
  obtain rfl := List.mem_singleton.mp hc'
  intro _ avoid body hb
  have hn : clause.checkedValues cx (callReadMap cx before info).2 avoid = none :=
    unread_unchecked (by decide +kernel)
  exact nomatch hn.symm.trans hb

end MixedPaths

/-! ### A position named as a constant

`versionRead` took the subscript `i` for the row's position `N`, whose
observation reads the constant 8. The element at `i` grew since the entry,
which no observation sees, so the version's element is not the store's. A
position a constant names no longer matches a subscript, and the read is an
observation of its own. -/

namespace ConstantPosition

def rowsV (xs : List (List Int)) : Owned := .fullArray (xs.map arrV)
def st0 : Cx := entryRoots cx (sigOf [("p", T.ref (T.arr (T.arr u64)), true)])
def observed : Cx :=
  { st0 with known := st0.known.map fun (r, d) => (r, { d with reads := [{ path := [.index "N"] }] }) }
def before : Cx :=
  ((observed.addNode (entryVerName "N") (.ver .base) u64).addValue "i" (.read (entryVerName "N") []) u64).applyAll
    [.form "r" "p^" [.index "i"] (T.ref (T.arr u64)) none]
def element : Place := (pl "xs").below [Layout.slots, 1]
def a : ArrivalAt cx :=
  { store := storeOf [("p", .ref (pl "xs")), ("xs", .owned (rowsV [[3], [3, 7]]))],
    entry := storeOf [("p", .ref (pl "xs")), ("xs", .owned (rowsV [[3], [3]]))], history := [rootOf "p"],
    place := fun r => some (pl (if r == "p^" then "xs" else r)), took := fun _ => none }
def v (own : List (String × Held) := []) : SValuation :=
  val a [(entryVerName "p^", rowsV [[3], [3]]), (entryVerName "N", u 1)] own
def info : CallInfo cx :=
  look "r" (T.arr u64) [{ route := none, body := .rel (.cmp .le (len (deref "q")) (lit 5)) }]
def frame : RelFrame cx.toRelSetting :=
  returnFrame cx [{ entryOf "q" (T.ref (T.arr u64)) (.ref element) with root := rootOf "p" }] (entryOf "out" u64 (o 0))
    a.store a.store a.history

#guard before.WellFormed && info.formedIn before && covers before a v
#guard (before.singleTarget "r").any fun t => targetAt cx before v a.store t (.ref element) (T.arr u64)
#guard !before.versionRead "p^" [.index "i"]
#guard
  let (t, m) := callReadMap cx before info
  let w := (v [("answer", o 0)]).supply (m.batch cx frame)
  let g := frameOf cx t (evalAll cx w t) a.entry a.store a.history
  covers (callContinuation cx before info) a w &&
    evalInt cx.toRelSetting frame (len (deref "q")) == some 2 &&
    evalInt cx.toRelSetting g (Term.toValues m [] (len (deref "q"))) == some 2

end ConstantPosition

/-! ### A range whose elements lie outside the path of its target

The parameter `r` of the call selects the slots of `p^[i]`, which the row
covers, while the range the frame holds has a slot of another row, which no
observation of `p^` sees and which has changed since the entry. A target's
elements had only to lie somewhere below the root. The array a range selects
is now the one its target's path names. -/

namespace RangeElsewhere

def rowsV (xs : List (List Int)) : Owned := .fullArray (xs.map arrV)
def target : RefTarget :=
  { cond := [], root := "p^", ver := entryVerName "p^", path := [.index "vi"], capture := .all }
def st0 : Cx := entryRoots cx (sigOf [("p", T.ref (T.arr (T.arr u64)), true), ("i", u64, false)])
def observed : Cx :=
  { st0 with known := st0.known.map fun (r, d) => (r, { d with reads := [{ path := [.index "i"] }] }) }
def before : Cx :=
  (observed.addValue "vi" (.read (entryVerName "i") []) u64).addNode "r" (.val (.summary [target])) (T.ref (T.arr u64))
def row (k : Nat) : Place := (pl "xs").below [Layout.slots, k]
def range (k : Nat) : Held := .range (row k).run [(row k).below [Layout.slots, 0]]
def a : ArrivalAt cx :=
  { store := storeOf [("p", .ref (pl "xs")), ("i", o 0), ("xs", .owned (rowsV [[3], [6]]))],
    entry := storeOf [("p", .ref (pl "xs")), ("i", o 0), ("xs", .owned (rowsV [[3], [5]]))],
    history := [rootOf "r"],
    place := fun r => some (pl (if r == "p^" then "xs" else r)), took := fun _ => none }
def v (k : Nat) (own : List (String × Held) := []) : SValuation :=
  val a [(entryVerName "p^", rowsV [[3], [5]]), (entryVerName "i", u 0)] (("r", range k) :: own)
def element : Term := .index (deref "q") (lit 0)
def info : CallInfo cx := look "r" (T.arr u64) [{ route := none, body := .rel (.cmp .le element (lit 9)) }]
def frame (k : Nat) : RelFrame cx.toRelSetting :=
  returnFrame cx [{ entryOf "q" (T.ref (T.arr u64)) (range k) with root := rootOf "r" }] (entryOf "out" u64 (o 0))
    a.store a.store a.history
/-- What the clause reads in the frame of the state's values. -/
def mapped (k : Nat) : Option Int :=
  let (t, m) := callReadMap cx before info
  evalInt cx.toRelSetting (frameOf cx t (evalAll cx (v k [("answer", o 0)]) t) a.entry a.store a.history)
    (Term.toValues m [] element)

#guard before.WellFormed && info.formedIn before && [0, 1].all fun k => covers before a (v k)
#guard (before.singleTarget "r").any fun t =>
  targetAt cx before (v 0) a.store t (range 0) (T.arr u64) && !targetAt cx before (v 1) a.store t (range 1) (T.arr u64)
-- Why the elements must be the path's: the other row changed since the entry.
-- The state gives the range none of its content.
#guard evalInt cx.toRelSetting (frame 0) element == some 3 && mapped 0 == some 3
#guard evalInt cx.toRelSetting (frame 1) element == some 6 &&
  (contentIn (evalAll cx (v 1) before) "r").isNone && mapped 1 != some 5

end RangeElsewhere

/-! ### A range of an array that holds no value

An empty range has no element whose value could show that its array is gone.
The array's version then has no content, and neither has the range's vector,
while the frame's range has one of no elements. The array of a range's
target now holds a value. -/

namespace ConsumedRange

def range : Held := .range (pl "xs").run []
def held : Cx := (({} : Cx).applyAll
  [.lit "X" (arrV [3, 7]) (T.arr u64), .declare "xs" "xs" "X" "xs0"]).addNode "r"
    (.val (.summary [{ cond := [], root := "xs", ver := "xs0", path := [], capture := .all }])) (T.ref (T.arr u64))
def before : Cx := held.applyAll [.write "xs" [] .consumed "xs1"]
def aHeld : ArrivalAt cx := { arriveCx [("xs", .owned (arrV [3, 7]))] with history := [rootOf "r"] }
def a : ArrivalAt cx := { arriveCx [("z", o 0)] with entry := aHeld.entry, history := [rootOf "r"] }
def small : RangeClause :=
  { name := "c", binders := [{ var := "k", lo := lit 0, hi := len (deref "q") }], guards := [],
    concl := [.cmp .le (.index (deref "q") (n "k")) (lit 9)] }
def info : CallInfo cx := look "r" (T.arr u64) [{ route := none, body := .range small }]
/-- Whether the vector the clause reads its elements from has a content. -/
def vector (st : Cx) (a : ArrivalAt cx) : Bool :=
  let (t, m) := callReadMap cx st info
  (m.deref "q").any fun y => (contentIn (evalAll cx (val a [] [("r", range), ("answer", o 0)]) t) y).isSome

#guard [(held, aHeld), (before, a)].all fun (st, a) =>
  st.WellFormed && info.formedIn st && covers st a (val a [] [("r", range)])
#guard (captureContents a.store range).isSome && !vector before a && vector held aHeld
#guard (before.singleTarget "r").any fun t =>
  !targetAt cx before (val a [] [("r", range)]) a.store t range (T.arr u64) &&
    targetAt cx held (val aHeld [] [("r", range)]) aHeld.store t range (T.arr u64)

end ConsumedRange

/-! ### A formal's capture whose type is not that of its referent

A read below an element of a range formal walks the element at the type the
capture's node gives, and the referent's version has a type of its own.
Nothing said the two were one. A well-formed state's descriptors now do. -/

namespace CaptureType

def target : RefTarget :=
  { cond := [], root := "p^", ver := entryVerName "p^", path := [.index "vi", .field "lo"], projection := some "&p" }
def st0 : Cx := entryRoots cx { sigOf [("p", T.ref (T.arr T.pair), true)] with ranges := [("p", .contiguous)] }
def retype (ty : T) (n : SNode cx) : SNode cx :=
  if ["&p", entryVerName "p"].contains n.name then ⟨n.name, n.kind, T.ref ty⟩ else n
def observed (ty : T) : Cx :=
  { st0 with
    nodes := st0.nodes.map (retype ty)
    known := st0.known.map fun (r, d) => (r, { d with reads := [{ path := [] }] }) }
/-- The state with the capture `&p`, and the parameter's version that holds
it, typed as a reference to `ty`. -/
def before (ty : T) : Cx :=
  ((observed ty).addValue "vi" (.lit (u 0)) u64).addNode "r" (.val (.summary [target])) (T.ref u64)
def slot : Place := (pl "xs").below [Layout.slots, 0]
def range : Held := .range (pl "xs").run [slot]
def pairs : Owned := .fullArray [pairV 3 4 0]
def a : ArrivalAt cx :=
  { arriveCx [("p", range), ("xs", .owned pairs)] with
    history := [rootOf "r"], place := fun r => some (pl (if r == "p^" then "xs" else r)) }
def v : SValuation :=
  val a [(entryVerName "p^", projectRange a.store [slot])]
    [("&p", range), ("r", .ref (slot.below [0])), ("answer", o 0)]
def info : CallInfo cx := look "r" u64 [{ route := none, body := .rel (.cmp .le (deref "q") (lit 9)) }]
def mapped (ty : T) : Option Held :=
  let (t, m) := callReadMap cx (before ty) info
  (m.deref "q").bind fun y => contentIn (evalAll cx v t) y

#guard [T.arr T.pair, T.arr u64].all fun ty => info.formedIn (before ty) && covers (before ty) a v &&
  ((before ty).singleTarget "r").any fun t => targetAt cx (before ty) v a.store t (.ref (slot.below [0])) u64
#guard sameHeld (mapped (T.arr T.pair)) (some (o 3)) && (mapped (T.arr u64)).isNone
#guard (before (T.arr T.pair)).WellFormed && !(before (T.arr u64)).WellFormed

end CaptureType

end ReturnReads

/-! ## An entry selection whose index depends on a returned field

The entry array has one slot, the exit array two. The returned field bt
controls either the first range of a later bound or the index directly.
The state describing the entry frame has no root for that field, so the
domain of the selection is owed at the exit, whose route binds it. -/

namespace LaterIndex

def arrayTy := T.ref (T.arr u64)
def ctx : PlaceCtx stSetting.toRelSetting :=
  { params := [("p", arrayTy)], written := ["p"], results := [("result", T.insn)] }
def slot (i : String) : Term := .index (.deref (.entry (n "p"))) (n i)
def ranges : Stated :=
  .range
    { name := "bounds"
      binders := [{ var := "i", lo := lit 0, hi := n "bt" }, { var := "j", lo := lit 0, hi := slot "i" }]
      guards := [], concl := [.cmp .le (lit 0) (n "j")] }
def direct : Stated := .rel (.cmp .le (lit 0) (slot "bt"))
def post (s : Stated) : Ensures := { route := some OnRoute.rRoute, body := s }
def fSig (s : Stated) : EntrySig stSetting :=
  { fn := "f", params := [("p", arrayTy, true)], ctx,
    contract := { params := ["p"], result := "result", requires := [], ensures := [post s] } }
def old := arrV [2]
def a : ArrivalAt stSetting :=
  { arrive [("p", .ref (pl "xs")), ("xs", .owned old)] [] [("p^", "xs")] with
    history := [rootOf "p"] }
def v := witness a [("entry p^", old)]
def enter (s : Stated) := entryFrame stSetting (fSig s) a
def st (s : Stated) := stateAtEntry stSetting (fSig s)
def addField (f : RelFrame stSetting.toRelSetting) (k : Int) : RelFrame stSetting.toRelSetting :=
  { f with roots := entryOf "bt" u64 (o k) :: f.roots }
def described (s : Stated) : Bool :=
  (modelsProblems (st s) (enter s) v).isEmpty &&
    (modelsProblems (st s) (addField (enter s) 1) v).contains "the name bt"

#guard (routeFailure setting ctx OnRoute.rRoute).isNone
#guard (statedFailure setting (routedCtx setting ctx OnRoute.rRoute) .postcondition ranges).isNone
#guard (statedFailure setting (routedCtx setting ctx OnRoute.rRoute) .postcondition direct).isNone
#guard described ranges && described direct
-- REL-4 owes the dereference before the indexed read, once each.
-- Erasing the earlier binder must preserve the entire sequence.
def baseRead : Term := .deref (.entry (n "p"))
def earlier : List Binder := [{ var := "i", lo := lit 0, hi := n "bt" }]
def exitOwes (s : Stated) : List Obligation :=
  owedAtExit (fSig s).contract { mayHold := some [1] } false (fun _ => some 1)
example : owedAtEntry (fSig ranges).contract = [] := rfl
example : owedAtEntry (fSig direct).contract = [] := rfl
example : exitOwes ranges =
    [.scopedDefined .postcondition 0 earlier baseRead, .scopedDefined .postcondition 0 earlier (slot "i"),
     .routed 0 1 ranges] := rfl
example : exitOwes direct =
    [.defined .postcondition 0 baseRead, .defined .postcondition 0 (slot "bt"), .routed 0 1 direct] := rfl
example : ranges.owedReads = [baseRead, slot "i"] := rfl
example : direct.owedReads = [baseRead, slot "bt"] := rfl

#guard (exitOwes ranges).any fun goal =>
  (goal.rootReads.any fun t => t.beq (n "bt")) && !(goal.rootReads.any fun t => t.beq (n "i"))
#guard ((enter ranges).lookup "bt").isNone
#guard decideStated setting (addField (enter ranges) 1) ranges
#guard !decideStated setting (addField (enter ranges) 2) ranges
#guard (slot "bt").definedIn setting (addField (enter direct) 0)
#guard !(slot "bt").definedIn setting (addField (enter direct) 1)

def now := storeOf [("p", .ref (pl "xs")), ("xs", .owned (arrV [5, 6]))]
def returned (r : Owned) :=
  returnFrame stSetting [entryOf "p" arrayTy (.ref (pl "xs"))] (entryOf "result" T.insn (.owned r))
    a.entry now a.history
def selected (s : Stated) (k : Int) : Bool :=
  decideStated setting (returned (branch k 6)) ((post s).atResult "result").1

#guard selected ranges 1 && !selected ranges 2
#guard selected direct 0 && !selected direct 1
-- In the frame of the route's fields the selection reads the entry array,
-- whose one slot bounds the returned field, while the exit array has two.
def onRoute (k : Int) (holds : RelFrame stSetting.toRelSetting → Bool) : Bool :=
  (payloadFrame stSetting (returned (branch k 6)) "result" OnRoute.rRoute).any holds
#guard onRoute 1 (decideDefinedFrom setting (slot "i") · earlier)
#guard onRoute 2 (!decideDefinedFrom setting (slot "i") · earlier)
#guard onRoute 0 ((slot "bt").definedIn setting ·)
#guard onRoute 1 (!(slot "bt").definedIn setting ·)
#guard evalInt setting (returned (branch 2 6)) (.index (deref "p") (lit 1)) == some 6
#guard evalRel setting (returned (jump 4)) (.isV (n "result") false "Branch") == some false
#guard (owedAtExit (fSig ranges).contract { mayHold := some [0] } false (fun _ => some 1)).isEmpty

end LaterIndex

/-! ## A single typed argument per parameter -/

namespace ArgumentKeys

open StateProbe.Bump (before after bumpInfo)

def good : CallInfo stSetting :=
  { bumpInfo with ctx := { params := [("p", T.ref T.pair)], written := ["p"], results := [("result", u64)] } }

#guard good.formedIn before
#guard !({ good with refs := [] } : CallInfo stSetting).formedIn before
#guard !({ good with refs := good.refs ++ good.refs } : CallInfo stSetting).formedIn before
#guard !({ good with values := [("p", "S")] } : CallInfo stSetting).formedIn before
#guard !({ good with refs := [("p", "S")] } : CallInfo stSetting).formedIn before
#guard !({ good with contract := { good.contract with result := "p" } } : CallInfo stSetting).formedIn before

-- A read of the updated pair supplies no entry read on its own.
#guard
  let m := (after.valuesFor ["r"]).2
  (m.deref "r").isSome && (m.entryDeref "r").isNone

-- Dropping signature formation from TransfersExtend admits two
-- descriptors for p^ or an ordinary binding of that private root.
def one := sig [("p", T.ref u64, true)]
def twice := sig [("p", T.ref u64, true), ("p", T.ref u64, true)]
def clashes := sig [("p", T.ref u64, true), ("p^", u64, false)]

#guard (stateAtEntry stSetting one).WellFormed
#guard !(stateAtEntry stSetting twice).WellFormed
#guard !(stateAtEntry stSetting clashes).WellFormed

#guard one.formed && !twice.formed && !clashes.formed
#guard !(sig [("p", T.ref u64, false)]).formed
#guard !(sig [("p", u64, true)]).formed
#guard !(sig [("result", u64, false)]).formed
#guard !({ one with ranges := [("p", .contiguous)] } : EntrySig stSetting).formed
#guard !({ one with ranges := [("absent", .contiguous)] } : EntrySig stSetting).formed
#guard (OverlappingActuals.fSig true).formed && (OverlappingActuals.fSig false).formed
#guard
  let s := OverlappingActuals.fSig true
  !({ s with ranges := s.ranges ++ s.ranges } : EntrySig stSetting).formed

end ArgumentKeys

/-! ## A length word determines whether offset zero exists

The word at path [0] is neither an ancestor nor a descendant of
the selected element [1]. It still supports the index operation. -/
namespace IndexSupport

def lengthWord (a : Owned) : Option Int := do
  let some (.int _ _ z) := a.at? [0] | none
  return z

def layout : StateSetting :=
  { stSetting with
    toRelSetting := { setting with
      slotsPath := fun _ => []
      slot := fun _ a z => do
        let k ← lengthWord a
        guard (0 ≤ z ∧ z < k)
        return z.toNat + 1
      measure := fun _ m a => if m == "len" then lengthWord a else none }
    typed := fun w ty => match ty with
      | .arr _ => w.tag?.isSome
      | _ => tTyped w ty
    measurePath := fun _ _ m => if m == "len" then some [0] else none }
def initial : ArrivalAt layout :=
  let s := storeOf [("xs", .owned (projV [1, 3, 7])), ("p", .ref (pl "xs"))]
  { store := s, entry := s, history := [rootOf "p"], took := fun _ => none,
    place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def finalStore (xs : List Int) : ArrivalAt layout :=
  { initial with store := initial.store.setRoot (rootOf "xs") (some (.owned (projV xs))) }
def contents : SValuation :=
  { base := fun _ => some (projV [1, 3, 7]), own := fun _ => none, place := initial.place, took := initial.took }
def st := entryRoots layout
  { fn := "first", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
    contract :=
      { params := ["p"], result := "out", ensures := [],
        requires := [.rel (.cmp .eq (.index (deref "p") (lit 0)) (lit 3))] } }
def agrees (a : ArrivalAt layout) := (checkCovers layout st a contents (fun _ => "")).problems.isEmpty

#guard agrees initial && agrees (finalStore [1, 3, 9])
#guard storeTyped layout st (finalStore [0, 3, 7]) && !agrees (finalStore [0, 3, 7])
#guard apart st initial "q^" ((pl "xs").below [2])
#guard !apart st initial "q^" ((pl "xs").below [1])
#guard !apart st initial "q^" ((pl "xs").below [0])

-- An extra start word is protected even on a failed lookup. Neither
-- descriptor is among the effect's written places.
def withStart := { layout with layoutSupport := fun _ _ _ => [[2]] }
def firstSlot : RowRegion := { path := [.index "i"] }
def protects (k : Int) (i : Nat) :=
  (firstSlot.parts withStart (fun _ => some k) (T.arr u64) (some (projV [1, 3, 7])) false).any
    fun p => p.path == [i] && p.support && !p.prefixOnly

#guard protects 0 0 && protects 0 2 && !protects 0 1
#guard protects 1 0 && protects 1 2
#guard firstSlot.places withStart (fun _ => some 0) (T.arr u64) (.ref (pl "xs"))
  (some (projV [1, 3, 7])) == some [((pl "xs").below [1])]

end IndexSupport

/-! ## The same printed path can name two different reads

The field lo of the version x is 3. The whole version named x.lo
contains 7. Both versions are genuine older nodes. -/
namespace ReadIdentity

def plain : St :=
  let st := (({} : St).addNode "x" (.ver .base) T.pair).addNode "x.lo" (.ver .base) u64
  { st with roots := [("r", "x.lo")], names := [("y", "r")] }
def field := plain.readVer "v x.lo" "x" [.field "lo"]
def a := arrive [("r", o 7)]
def v := witness a [("x", pairV 3 4 5), ("x.lo", u 7)]

#guard field.WellFormed && covered field a v && heldAt stSetting field a ["y"] && valueOf field v "v x.lo" == some 3
#guard Interfaces.valuesForHolds plain ["y"] a v
#guard Interfaces.valuesForHolds field ["y"] a v
#guard
  let (t, m) := field.valuesFor ["y"]
  (m.name "y").any fun x => valueOf t v x == some 7 && valueOf t v "v x.lo" == some 3

def fork := (stateAtEntry cx (sigOf [("r", u64, false)])).perform (.lit "one" (u 1) u64)
def arm := fork.perform (.write "r" [] (.value "one") "changed")
def loop (site : String) : HeaderInfo := { name := site, writes := [("r", { path := [] })] }
def call (site : String) : CallInfo stSetting := { OverlappingActuals.nested with site }

#guard joinFormed "J" fork [fork, arm] && (join cx "J" fork [fork, arm]).WellFormed
#guard !joinFormed "v" fork [fork, arm] || (join cx "v" fork [fork, arm]).WellFormed
#guard (loop "L").formedIn fork [] && (header cx never fork (loop "L")).WellFormed
#guard !(loop "v").formedIn fork [] || (header cx never fork (loop "v")).WellFormed
#guard
  let st := entryRoots stSetting (OverlappingActuals.fSig false)
  (call "C").formedIn st && (!(call "v").formedIn st || (callContinuation stSetting st (call "v")).WellFormed)
-- Distinct roots can cause two allocations *in one header* to
-- take the name L r summary, even with no collision in the input.
def roots := (Summary.entering.addNode "z" (.ver .base) u64).setRoot "r summary" "z"
def both : HeaderInfo := { Summary.h1 with writes := [("r summary", { path := [] })] }
#guard Summary.h1.formedIn roots []
#guard !both.formedIn roots []

-- The temporary itself is named v. Neither of the helper values
-- for its extent may occupy the namespace of version reads.
def extent : Act cx := .form "v" "xs" [] (T.ref (T.arr u64)) (some (lit 1))
#guard extent.formedIn RetainedRead.base
#guard (RetainedRead.base.perform extent).WellFormed
#guard covers (RetainedRead.base.perform extent) RetainedRead.prior RetainedRead.w

-- The first read already gave lo an alias. Reading it as the lower
-- endpoint can allocate a second alias before the binder is created.
def endpoints : Cx :=
  let s := ({} : Cx).applyAll [.lit "one" (u 1) u64, .declare "lo" "lo" "one" "lo0",
    .declare "hi" "hi" "one" "hi0"]
  (s.valuesFor ["lo"]).1
def counted : HeaderInfo :=
  { Binder.h with counted := Binder.h.counted.map fun b => { b with value := "read v lo0" } }

#guard endpoints.WellFormed && endpoints.canon "v lo0" == "one"
#guard Binder.h.formedIn endpoints [] && (header cx never endpoints Binder.h).WellFormed
#guard !counted.formedIn endpoints [] || (header cx never endpoints counted).WellFormed

end ReadIdentity

/-! ## A reachable join with a missing input

The first edge reaches the join immediately. The omitted arm depends
on itself, so closing the order only under *all* dependencies misses
the join. The complete example uses an ordinary step for that arm. -/
namespace PartialOrder

inductive Point where
  | start | arm | merge
  deriving DecidableEq, BEq

inductive Graph where
  | cycle | complete

instance : SymCode Graph Point cx where
  into
    | _, .start => .entry (sigOf [])
    | .cycle, .arm => .step .arm []
    | .complete, .arm => .step .start []
    | _, .merge => .join "J" .start [(.start, []), (.arm, [])]
  order
    | .cycle => [.start]
    | .complete => [.start, .arm, .merge]
  nextInputs _ _ := []

def points : List Point := [.start, .arm, .merge]
#guard (stateAt Graph.cycle never Point.start).isSome && (stateAt Graph.cycle never Point.merge).isNone
#guard !SymCode.orderedOn Graph.cycle points
#guard SymCode.orderedOn Graph.complete points && (stateAt Graph.complete never Point.merge).isSome

end PartialOrder

/-! ## An input with the fork's nodes but no fork facts or carried forms -/
namespace ForkEvidence

def bare : Cx := ({} : Cx).perform (.lit "three" (u 3) u64)
def bound := Rel.cmp .le (n "three") (lit 4)
def fact := bare.addFact "from fork" [] (.rel bound) .entry
def carried : Cx := { bare with carried := [⟨"carried", bound⟩] }

#guard [bare, fact, carried].all fun st => st.WellFormed && joinFormed "J" st [st, st]
#guard !joinFormed "J" fact [fact, bare]
#guard !joinFormed "J" carried [bare, carried]

end ForkEvidence

/-! ## Truth of a clause does not grant field access -/
namespace ClauseAccess

def testField (f : String) : Stated := .rel (.cmp .lt (.field (n "p") f) (lit 1))
def entry (f : String) : EntrySig stSetting :=
  { sig [("p", T.pair, false)] [testField f] with ctx := { params := [("p", T.pair)] } }
def call (f : String) : CallInfo stSetting :=
  { callee := "pair", result := "ret", resultTy := T.pair, values := [], site := "C",
    ctx := { results := [("p", T.pair)] },
    contract :=
      { params := [], result := "p", requires := [],
        ensures := [{ route := none, body := testField f }] } }
def a := arrive [("p", .owned (pairV 0 0 0))]

#guard ["lo", "secret"].all fun f => decideStated setting (entryFrame stSetting (entry f) a) (testField f)
#guard (statedFailure setting (entry "secret").ctx .requirement (testField "secret")).isSome
#guard (statedFailure setting (call "secret").ctx .postcondition (testField "secret")).isSome
#guard (entry "lo").formed && (call "lo").formedIn {}
#guard !(entry "secret").formed
#guard !(call "secret").formedIn {}

end ClauseAccess

/-! ## A frozen position and the later read of the same expression

Only slot zero is in p's entry footprint. Writing through r changes
the other slot. Writing through q changes which slot the expression
selects, without changing the binding q itself. -/
namespace MovingIndex

def env : StateSetting :=
  { stSetting with rowWrites := fun _ => [("q", { path := [] }), ("r", { path := [] })] }
def element := Term.index (deref "p") (deref "q")
def clause := Stated.rel (.cmp .le (lit 0) element)
def signature : EntrySig env :=
  { fn := "moveIndex", params := [("p", T.ref (T.arr u64), true), ("q", T.ref u64, true),
      ("r", T.ref u64, true)],
    ctx := { params := [("p", T.ref (T.arr u64)), ("q", T.ref u64), ("r", T.ref u64)],
             written := ["q", "r"] }
    contract := { params := ["p", "q", "r"], result := "out", requires := [clause], ensures := [] } }
def start : ArrivalAt env :=
  let s := storeOf [("xs", .owned (arrV [3, 7])), ("p", .ref (pl "xs")), ("k", o 0),
    ("q", .ref (pl "k")), ("r", .ref EqualExtents.p1)]
  { store := s, entry := s, history := [rootOf "p", rootOf "q", rootOf "r"],
    place := fun x => some (match x with
      | "p^" => pl "xs"
      | "q^" => pl "k"
      | "r^" => EqualExtents.p1
      | _ => pl x), took := fun _ => none }
def initial := (stateAtEntry env signature).applyAll [.lit "nine" (u 9) u64, .lit "one" (u 1) u64]
def first := initial.perform (.through "&r" [] (.value "nine") "wr")
def second := first.perform (.through "&q" [] (.value "one") "wq")
def a1 : ArrivalAt env :=
  { start with store := start.store.setRoot (rootOf "xs") (some (.owned (arrV [3, 9]))) }
def a2 : ArrivalAt env := { a1 with store := a1.store.setRoot (rootOf "k") (some (o 1)) }
def v : SValuation :=
  { base := fun x => [("entry p^", arrV [3, 7]), ("entry q^", u 0), ("entry r^", u 7)].lookup x
    own := fun _ => none, place := start.place, took := start.took }

def mapped (st : State env) (a : ArrivalAt env) : Option Int :=
  let f := pointFrame env st v a
  let (t, m) := st.valuesFor ["p", "q"] (requests := some clause.readUses)
  let w := v.supply (m.batch env f)
  let g := frameOf env t (evalAll env w t) f.entry f.now f.history
  evalInt setting g (Term.toValues m [] element)

#guard signature.formed && (statedFailure setting signature.ctx .requirement clause).isNone
#guard apart initial start "r^" EqualExtents.p1 && !apart initial start "r^" EqualExtents.p0
#guard apart first a1 "q^" (pl "k") && second.rootVer "q" == some "entry q"
#guard (checkCovers env second a2 v (fun _ => "")).problems.isEmpty
#guard evalInt setting (pointFrame env second v a2) element == some 9
#guard mapped first a1 == some 3
#guard mapped second a2 == some 9
#guard (first.valuesFor ["p", "q"] (requests := some clause.readUses)).2.inputs.isEmpty
#guard (second.valuesFor ["p", "q"] (requests := some clause.readUses)).2.inputs.length == 1

end MovingIndex

/-! ## ValuesForCovered: a constant the two stores hold at different values

A formal's version agrees with the store at the positions its contract
observes, each evaluated in the activation's entry store. `State.depKept`
takes a named constant as such a position, and the clause reads the constant
in the store at the point. Where the entry store holds 0 for `N` and the
store at the point 1, the version agrees at position 0 alone, and the read at
`N` gives 7 where the arrival holds 9. No step of an execution changes a
constant (`reaches_keeps_constants`), and `ReadSources` asks for that of the
arrival, which this one lacks (`not_sourced`). -/

namespace ConstantMoved

def element : Term := .index (deref "p") (n "N")
def clause : Stated := .rel (.cmp .le (lit 0) element)
def st : Cx := entryRoots cx (sigOf [("p", T.ref (T.arr u64), true)] [clause])
def at' (k second : Int) : Store :=
  { roots := (.constant "N", o k) ::
      (storeOf [("p", .ref (pl "xs")), ("xs", .owned (arrV [3, second]))]).roots }
def a (k : Int) : ArrivalAt cx :=
  { store := at' k 9, entry := at' 0 7, history := [rootOf "p"],
    place := fun r => some (pl (if r == "p^" then "xs" else r)), took := fun _ => none }
def v : SValuation := val (a 0) [("entry p^", arrV [3, 7])] [("&p", .ref (pl "xs"))]
def source (k : Int) : Option Int := evalInt cx.toRelSetting (pointFrame cx st v (a k)) element
def mapped (k : Int) : Option Int :=
  let (t, m) := st.valuesFor ["p", "N"] (requests := some clause.readUses)
  let g := frameOf cx t (evalAll cx v t) (a k).entry (a k).store (a k).history
  evalInt cx.toRelSetting g (Term.toValues m [] element)

#guard st.WellFormed && st.bindingsApart ["p", "N"]
#guard (st.valuesFor ["p", "N"] (requests := some clause.readUses)).2.inputs.isEmpty
#guard [0, 1].all fun k => covers st (a k) v && heldAt cx st (a k) ["p", "N"]
#guard (st.singleTarget "&p").any fun t => targetAt cx st v (a 1).store t (.ref (pl "xs")) (T.arr u64)
#guard constantsKept cx.toRelSetting (a 0).entry (a 0).store
#guard source 0 == some 3 && mapped 0 == some 3
#guard !constantsKept cx.toRelSetting (a 1).entry (a 1).store
#guard source 1 == some 9 && mapped 1 == some 7

theorem not_sourced : ¬ ReadSources cx st v (a 1) clause.readUses := by
  intro h
  have hu : (⟨[], "p", element, some false⟩ : ReadUse) ∈ clause.readUses := List.mem_cons_self
  have hk := (h _ hu).1 "N" _ _ rfl
  have e := congrArg (fun x => sameHeld x (some (o 0))) hk
  change true = false at e
  contradiction

end ConstantMoved

/-! ## ValuesForCovered: a kept position whose own read no formal observes

The slot `p^[deref q]` reads depends on the referent of `q`. The version of
that referent agrees with the store at what the formal of `q` observes
alone. In the state below, which `State.WellFormed` admits, the formal
observes nothing, so the referent moves from 0 to 1 under its entry version.
`State.depKept` asked only that the root still have that version, so the
read took slot 0 of the version of `p^` and gave 7 where the arrival holds 9.
It now asks that the formal observe the read. A formal that `formalReads`
gives observes every read of its parameter in the contract, the one of the
index too, as the state of `MovingIndex` does. -/

namespace UnobservedPosition

open MovingIndex

def silent : State env :=
  { first with known := first.known.map fun (r, d) =>
      (r, if d.parameter == "q" then { d with reads := [], writes := [], requirements := [], postconditions := [] }
        else d) }
def index : List ReadUse := (deref "q").readUses []
def observes (st : State env) : Bool :=
  st.known.any fun (_, d) => d.parameter == "q" && index.all fun u =>
    u.selection == none || d.requirements.any u.same

#guard silent.WellFormed && (checkCovers env silent a2 v (fun _ => "")).problems.isEmpty
#guard silent.bindingsApart ["p", "q"] && heldAt env silent a2 ["p", "q"]
#guard constantsKept env.toRelSetting a2.entry a2.store
#guard (silent.valuesFor ["p", "q"] (requests := some clause.readUses)).2.inputs.length == 2
#guard evalInt setting (pointFrame env silent v a2) element == some 9
#guard mapped silent a2 == some 9
#guard observes first && !observes silent

end UnobservedPosition

/-! ## ValuesForCovered: two formals that freeze a name at different values

A kept position's own read can be observed by the formal of its reference at
another place. Both formals below list each read of the clause, and the one of
`q` also lists `N` as a parameter, whose entry version holds 1, where the
clause reads the constant `N`, 0 in both stores. So that formal compares
position 1 of `q^`, the clause reads position 0, and position 0 moves from 0
to 1 under the entry version of `q^`. The read gave 7 where the arrival
holds 9 while `State.depKept` did not compare the parameter lists. Formals
of one signature have one parameter list. -/

namespace ForeignParameters

def element : Term := .index (deref "p") (.index (deref "q") (n "N"))
def clause : Stated := .rel (.cmp .le (lit 0) element)
def params : List (String × T × Bool) := [("p", T.ref (T.arr u64), true), ("q", T.ref (T.arr u64), true)]
def plain : Cx := (entryRoots cx (sigOf params [clause])).addNode (entryVerName "N") (.ver .base) u64
def foreign : Cx :=
  { plain with known := plain.known.map fun (r, d) =>
      (r, if d.parameter == "q" then { d with params := ["q", "N"] } else d) }
def at' (first second : Int) : Store :=
  { roots := (.constant "N", o 0) ::
      (storeOf [("p", .ref (pl "xs")), ("q", .ref (pl "ys")), ("xs", .owned (arrV [3, second])),
        ("ys", .owned (arrV [first, 0]))]).roots }
def a : ArrivalAt cx :=
  { store := at' 1 9, entry := at' 0 7, history := [rootOf "p", rootOf "q"],
    place := fun r => some (pl (if r == "p^" then "xs" else if r == "q^" then "ys" else r)), took := fun _ => none }
def v : SValuation :=
  val a [("entry p^", arrV [3, 7]), ("entry q^", arrV [0, 0]), (entryVerName "N", u 1)]
def mapped : Option Int :=
  let f := pointFrame cx foreign v a
  let (t, m) := foreign.valuesFor ["p", "q", "N"] (requests := some clause.readUses)
  let w := v.supply (m.batch cx f)
  let g := frameOf cx t (evalAll cx w t) a.entry a.store a.history
  evalInt cx.toRelSetting g (Term.toValues m [] element)
def index : List ReadUse := (Term.index (deref "q") (n "N")).readUses []

#guard foreign.WellFormed && covers foreign a v && !covers plain a v
#guard foreign.bindingsApart ["p", "q", "N"] && heldAt cx foreign a ["p", "q", "N"]
#guard constantsKept cx.toRelSetting a.entry a.store
#guard foreign.known.any fun (_, d) => d.parameter == "q" && index.all fun u =>
  u.selection == none || d.requirements.any u.same
#guard evalInt cx.toRelSetting (pointFrame cx foreign v a) element == some 9
#guard mapped == some 9

end ForeignParameters

/-! ## ValuesForCovered: a formal that observes its referent at another type

A formal's positions are observed at the type of its referent's version, and
a clause reads through the reference at the type of the reference. In the
state below, which `State.WellFormed` admits, the capture of `q` and the
version of `q^` have the type `bool`, which has no elements, while the entry
version of `q`, a conditional one, has the type of a reference to an array.
The state gives that version no path, so it maps no read of `q^`. The formal
of `q` lists the read of the index `q^[0]` and observes nothing there, so slot
0 of `q^` moves from 0 to 1 under its entry version. The value mapped for
`p^`, read at the index's value 1, gave 7 where the arrival holds 9 while
`State.depKept` did not compare the two types. A state built by `entryRoots`
gives these nodes one type. -/

namespace ForeignReferent

def index : Term := .index (deref "q") (lit 0)
def element : Term := .index (deref "p") index
def clause : Stated := .rel (.cmp .le (lit 0) element)
def params : List (String × T × Bool) := [("p", T.ref (T.arr u64), true), ("q", T.ref (T.arr u64), true)]
def plain : Cx := entryRoots cx (sigOf params [clause])
def blind : Cx :=
  { plain with nodes := plain.nodes.flatMap fun k =>
      if k.name == "entry q^" then [{ k with ty := T.bool }]
      else if k.name == "&q" then [{ k with ty := T.ref T.bool }]
      else if k.name == "entry q" then
        [{ k with kind := .ver (.cond [] none "q shown" "q shown") },
          { name := "q shown", kind := .ver (.value "&q"), ty := T.ref T.bool }]
      else [k] }
def at' (first second : Int) : Store :=
  storeOf [("p", .ref (pl "xs")), ("q", .ref (pl "ys")), ("xs", .owned (arrV [3, second])),
    ("ys", .owned (arrV [first, 0]))]
def a : ArrivalAt cx :=
  { store := at' 1 9, entry := at' 0 7, history := [rootOf "p", rootOf "q"],
    place := fun r => some (pl (if r == "p^" then "xs" else if r == "q^" then "ys" else r)), took := fun _ => none }
def v : SValuation := val a [("entry p^", arrV [3, 7]), ("entry q^", arrV [0, 0])]
/-- What the value `valuesFor` gives `p^` holds at slot 1, the index's value. -/
def mapped : Option Int :=
  let f := pointFrame cx blind v a
  let (t, m) := blind.valuesFor ["p", "q"] (requests := some clause.readUses)
  let w := v.supply (m.batch cx f)
  let g := frameOf cx t (evalAll cx w t) a.entry a.store a.history
  (m.deref "p").bind fun y => evalInt cx.toRelSetting g (.index (.name y) (lit 1))

#guard blind.WellFormed && covers blind a v && !covers plain a v
#guard blind.bindingsApart ["p", "q"] && heldAt cx blind a ["p", "q"]
#guard constantsKept cx.toRelSetting a.entry a.store
#guard !blind.readsTarget "entry q"
#guard evalInt cx.toRelSetting (pointFrame cx blind v a) index == some 1
#guard evalInt cx.toRelSetting (pointFrame cx blind v a) element == some 9
#guard mapped == some 9

end ForeignReferent

/-! ## ValuesForCovered: a slot past the length

A position a formal does not freeze is compared at every offset below the
measure `len`. The setting `long` has a slot 1 in a storage whose `len` is 1,
so the entry version agrees with the store at slot 0 alone. The clause reads
the slot `q^` selects, which is slot 1, and the read of the entry version
gives 7 where the arrival holds 9. `StateLaws.slot_outside` excludes such a
setting (`not_lawful`). -/

namespace SlotPastLength

def long : StateSetting :=
  { cx with toRelSetting :=
      { RelProbe.setting with slot := fun (t : T) w z =>
          if t == T.wordStorage && decide (0 ≤ z ∧ z < 2) then some z.toNat else tSlot t w z } }
def words (second : Int) : Owned :=
  .agg false 0 (Parts.ofList [some (u 1), some (u 2), some (u 0), some (projV [5, second])])
def element : Term := .index (deref "p") (deref "q")
def clause : Stated := .rel (.cmp .le (lit 0) element)
def signature : EntrySig long :=
  { fn := "f", params := [("p", T.ref T.wordStorage, true), ("q", T.ref u64, true)], ctx := {}
    contract := { params := ["p", "q"], result := "result", requires := [clause], ensures := [] } }
/-- The clause as one a postcondition states, whose index no formal freezes. -/
def st : State long :=
  let st := entryRoots long signature
  { st with known := st.known.map fun (r, d) => (r, { d with requirements := [], postconditions := d.requirements }) }
def at' (i second : Int) : Store :=
  storeOf [("p", .ref (pl "xs")), ("q", .ref (pl "k")), ("xs", .owned (words second)), ("k", o i)]
def a (i : Int) : ArrivalAt long :=
  { store := at' i 9, entry := at' i 7, history := [rootOf "p", rootOf "q"],
    place := fun r => some (pl (if r == "p^" then "xs" else if r == "q^" then "k" else r)), took := fun _ => none }
def v (i : Int) : SValuation :=
  { base := fun x => [("entry p^", words 7), ("entry q^", u i)].lookup x, own := fun _ => none,
    took := (a i).took, place := (a i).place }
def source (i : Int) : Option Int := evalInt long.toRelSetting (pointFrame long st (v i) (a i)) element
def mapped (i : Int) : Option Int :=
  let f := pointFrame long st (v i) (a i)
  let (t, m) := st.valuesFor ["p", "q"] (requests := some clause.readUses)
  let w := (v i).supply (m.batch long f)
  let g := frameOf long t (evalAll long w t) f.entry f.now f.history
  evalInt long.toRelSetting g (Term.toValues m [] element)

#guard [0, 1].all fun i => st.WellFormed && (checkCovers long st (a i) (v i) (fun _ => "")).problems.isEmpty
#guard [0, 1].all fun i => st.bindingsApart ["p", "q"] && heldAt long st (a i) ["p", "q"]
#guard long.measure T.wordStorage "len" (words 9) == some 1 && long.slot T.wordStorage (words 9) 1 == some 1
#guard source 0 == some 5 && mapped 0 == some 5
#guard source 1 == some 9 && mapped 1 == some 7

theorem not_lawful : ¬ StateLaws long := by
  intro laws
  have outside := (laws.slot_outside T.wordStorage u64 (words 9) 1 rfl (by
    intro k e
    have e : some (1 : Int) = some k := e
    cases e
    decide)).1
  have e : some (1 : Nat) = none := outside
  contradiction

end SlotPastLength

/-! ## ValuesForCovered: an entry version of another type

A reference's path is resolved at the type of its root's current version,
and the read of the entry store reads the root's entry version at the type
that version has. In the state below, which `State.WellFormed` admits, the
current version of `xs` is a `Pair` and its entry version an `Insn`, whose
field `lo` this setting puts in the second part. The reference selects the
first part of `xs`, which holds 3, and the read mapped for the entry store
gives the second, 9. The statement now asks that an entry version it is
given have the type of its root's current version, which these two lack
(`entry_typed`). The versions of one type read 3. -/

namespace EntryRetyped

def swap : StateSetting :=
  { cx with toRelSetting :=
      { RelProbe.setting with field := fun (t : T) f =>
          match t, f with
          | .insn, "lo" => some (1, u64)
          | t, f => tField t f } }
def element : Term := .deref (.entry (n "y"))
def clause : Stated := .rel (.cmp .le (lit 0) element)
/-- `y` refers to the field `lo` of `xs`, whose entry version has the type `ty`. -/
def st (ty : T) : State swap :=
  ((({} : State swap).addNode "xs0" (.ver .base) T.pair).addNode "entry xs" (.ver .base) ty
    |>.setRoot "xs" "xs0").applyAll
      [.form "r" "xs" [.field "lo"] (T.ref u64) none, .declare "y" "y" "r" "y1"]
def ev (r : String) : Option String := if r == "xs" then some "entry xs" else none
def a : ArrivalAt swap :=
  let s := storeOf [("xs", .owned (pairV 3 9 0)), ("y", .ref ⟨rootOf "xs", [0]⟩)]
  { store := s, entry := s, history := [rootOf "y"], place := fun r => some (pl r), took := fun _ => none }
def v : SValuation :=
  { base := fun x => [("xs0", pairV 3 9 0), ("entry xs", pairV 3 9 0)].lookup x, own := fun _ => none,
    took := a.took, place := a.place }
def source (ty : T) : Option Int := evalInt swap.toRelSetting (pointFrame swap (st ty) v a) element
def mapped (ty : T) : Option Int :=
  let (t, m) := (st ty).valuesFor ["y"] ev (some clause.readUses)
  let g := frameOf swap t (evalAll swap v t) a.entry a.store a.history
  evalInt swap.toRelSetting g (Term.toValues m [] element)

#guard [T.pair, T.insn].all fun ty => (st ty).WellFormed && (checkCovers swap (st ty) a v (fun _ => "")).problems.isEmpty
#guard [T.pair, T.insn].all fun ty => (st ty).bindingsApart ["y"] && heldAt swap (st ty) a ["y"]
#guard [T.pair, T.insn].all fun ty =>
  ((st ty).valuesFor ["y"] ev (some clause.readUses)).2.inputs.isEmpty && (st ty).isVer "entry xs"
#guard ((st T.insn).singleTarget "r").any fun t => targetAt swap (st T.insn) v a.entry t (.ref ⟨rootOf "xs", [0]⟩) u64
#guard source T.pair == some 3 && mapped T.pair == some 3
#guard source T.insn == some 3 && mapped T.insn == some 9

theorem entry_typed : ¬ ∀ r ver, ev r = some ver → ver = entryVerName r ∧ (st T.insn).isVer ver = true ∧
    ∀ cur, (st T.insn).rootVer r = some cur → (st T.insn).tyOf ver = (st T.insn).tyOf cur := by
  intro h
  have e : some T.insn = some T.pair := (h "xs" "entry xs" rfl).2.2 "xs0" rfl
  cases e

end EntryRetyped

/-! ## ValuesForCovered: a formal's version with no content, or outside its type's range

An observation below a selection that fails is the same of every content and
of none: a slot of a fixed array past its length, a field its type does not
have. Where the formal of `p` observes only such a position, the version of
`p^` could have no content, or one outside the range of its type, while the
store held a value. The formal observes every read of the clause, so
`State.knownSelection` maps `p^` to the read of that version, which then has
no content, or breaks the type's fact. `formalAgreement` now also asks that
the version of a formal that is no range and is observed have a content
exactly where the store does, and that both lie in its type's range. -/

namespace UnobservedContent

def signature (ty : T) (clause : Stated) : EntrySig cx := sigOf [("p", T.ref ty, true)] [clause]
/-- The entry's state with a second version of `p^`, `p1`. -/
def st (ty : T) (clause : Stated) : Cx :=
  ((entryRoots cx (signature ty clause)).addNode "p1" (.ver .base) ty).setRoot "p^" "p1"
def a (w : Owned) : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "xs")), ("xs", .owned w)] [] [("p^", "xs")] with history := [rootOf "p"] }
def v (w : Owned) (later : Option Owned) : SValuation :=
  val (a w) (("entry p^", w) :: later.toList.map fun x => ("p1", x))
/-- What `valuesFor` maps `p^` to holds. -/
def mapped (ty : T) (clause : Stated) (w : Owned) (later : Option Owned) : Option Held :=
  let (t, m) := (st ty clause).valuesFor ["p"] (requests := some clause.readUses)
  (m.deref "p").bind (contentIn (evalAll cx (v w later) t))
def factsHeld (ty : T) (clause : Stated) (w : Owned) (later : Option Owned) : Bool :=
  covers ((st ty clause).valuesFor ["p"] (requests := some clause.readUses)).1 (a w) (v w later)

/-- The slot 5 of an array of two elements. -/
def past : Stated := .rel (.cmp .le (lit 0) (.index (deref "p") (lit 5)))
/-- A field an integer does not have. -/
def lacked : Stated := .rel (.cmp .le (lit 0) (.field (deref "p") "lo"))

#guard (st (T.projection u64) past).WellFormed && (st u64 lacked).WellFormed
#guard (st (T.projection u64) past).bindingsApart ["p"] && heldAt cx (st (T.projection u64) past) (a (projV [1, 2])) ["p"]
#guard ((st (T.projection u64) past).valuesFor ["p"] (requests := some past.readUses)).2.inputs.isEmpty
#guard ((st u64 lacked).valuesFor ["p"] (requests := some lacked.readUses)).2.inputs.isEmpty
#guard (mapped (T.projection u64) past (projV [1, 2]) none).isNone
#guard !factsHeld u64 lacked (u 1) (some (.int 64 false (-1)))
#guard !covers (st (T.projection u64) past) (a (projV [1, 2])) (v (projV [1, 2]) none)
#guard !covers (st u64 lacked) (a (u 1)) (v (u 1) (some (.int 64 false (-1))))
-- A version with another content of its type's range is covered, and its reads hold.
#guard covers (st (T.projection u64) past) (a (projV [1, 2])) (v (projV [1, 2]) (some (projV [3])))
#guard factsHeld (T.projection u64) past (projV [1, 2]) (some (projV [3]))
#guard covers (st u64 lacked) (a (u 1)) (v (u 1) (some (u 2))) && factsHeld u64 lacked (u 1) (some (u 2))

end UnobservedContent

/-! ## The address of an element reborrow from a formal range -/
namespace ElementAddress

open EqualExtents

def source := (entryRoots cx lookupSig).perform (.lit "zero" (u 0) u64)
def fromSlot : Act cx := .form "point" "p^" [.index "zero"] (T.ref u64) none
def formedPoint := source.perform fromSlot
def projection := val receiving [("entry p^", projV [7])] [("&p", passed)]

#guard covers source receiving projection && fromSlot.formedIn source && formedPoint.WellFormed
#guard placeUnder cx source projection "p^" [.index "zero"] == some (slot 1)
#guard sameHeld (contentIn (evalAll cx projection formedPoint) "point") (some (.ref (slot 1)))
#guard (formedPoint.singleTarget "point").any fun t =>
  throughPlace cx formedPoint projection receiving.store "point" t [] == some (slot 1)

end ElementAddress

/-! ## A range capture between acts and in a loop summary -/
namespace CaptureStep

open EqualExtents

def temp := operands.perform (formSlice left 1)
def original := witnessFor [slot 0] 1
def other := witnessFor [slot 1] 1
-- The state gives a length-one range the element its act formed it of, and
-- no content where the values hold another, wherever the frame's reference is.
#guard covers temp machine original && !covers temp machine other
#guard realizesSlice left [slot 0] 1 && !realizesSlice left [slot 1] 1
#guard !covers (named left) (withBinding 7) original && !covers (named left) (withBinding 7) other
#guard covers (named right) (withBinding 7) other

example : ActOutput operands (formSlice left 1) original original :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

example : ¬ ActOutput operands (formSlice left 1) original other := by
  intro h
  have e := congrArg (fun x => sameHeld x (some (.range (pl "xs").run [slot 0]))) (h.2 "r" rfl)
  change true = false at e
  contradiction

def incoming := named right
def loop : HeaderInfo :=
  { name := "L", writes := [], summaries := [("r", locationsOf incoming "r")] }
def summaryValue (i : Nat) :=
  (loop.withSummaries incoming (withBinding 7) other).supply
    [("L r summary", some (.range (pl "xs").run [slot i]))]

#guard loop.summaries == [("r", [runOf "xs"])]
#guard loop.formedIn incoming [] && covers incoming (withBinding 7) (summaryValue 0)
#guard summaryHolds incoming loop (summaryValue 1) (withBinding 7)
#guard !summaryHolds incoming loop (summaryValue 0) (withBinding 7)
#guard summaryHolds incoming loop (loop.withSummaries incoming (withBinding 7) (summaryValue 0)) (withBinding 7)
#guard covers (header cx never incoming loop) (withBinding 7) (summaryValue 1)
#guard !covers (header cx never incoming loop) (withBinding 7) (summaryValue 0)

end CaptureStep

/-! ## A payload of an element of a run

A match of `part^[i]` binds a reference below that element, whose offset is
among those the run captured [REF-1, OWN-13]. Its path starts with the
offset: below a run itself there is no variant. -/
namespace ElementPayload

open EqualExtents

def branches : Owned := .agg false 0 (Parts.ofList [some (u 2), some (u 2), some (u 0),
  some (.agg false 0 (Parts.ofList [some (branch 4 6), some (branch 5 7)]))])
def arrival : ArrivalAt cx := { arriveCx [("xs", .owned branches)] with history := [rootOf "r"] }
def runTy := T.ref (T.arr T.insn)
def before : Cx := ({} : Cx).applyAll
  [.lit "data" branches (T.arr T.insn), .declare "xs" "xs" "data" "xs0",
   .lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "i2" (u 2) u64,
   .formRange "r" "size" "xs" [] runTy (slice "i1" "i2") (lit 1)]
def v := val arrival [] [("r", .range (pl "xs").run [slot 1])]
def part (path : SPath) (ty : T := T.ref u64) : Act cx := .refPart "p" "r" path ty
def payload := part [.index "i0", .payload "Branch" "c"]
def nine := (before.perform payload).applyAll [.lit "nine" (u 9) u64]
def write : Act cx := .through "p" [] (.value "nine") "write"

#guard before.WellFormed && payload.formedIn before && (before.perform payload).WellFormed
#guard covers (before.perform payload) arrival v
#guard match contentIn (evalAll cx v (before.perform payload)) "p", contentIn (evalAll cx v (before.perform (part [.index "i0"] (T.ref T.insn)))) "p" with
  | some (.ref q _), some (.ref e _) => e == slot 1 && q == (slot 1).below [1]
  | _, _ => false
#guard sameHeld (arrival.store.get? ((slot 1).below [1])) (some (o 7))
#guard write.formedIn nine && (nine.perform write).WellFormed
-- A path that names no element, one past a reference to an element, and a
-- type that is not the place's are refused.
#guard !(part [.payload "Branch" "c"]).formedIn before && !(part [] runTy).formedIn before
#guard !(part [.index "i0", .payload "Branch" "c"] (T.ref T.insn)).formedIn before
#guard !(part [.index "i0", .field "missing"]).formedIn before

-- A part of the element, taken through a reference to the element, is the same
-- place as the one taken of the run.
def element := before.perform (.refPart "whole" "r" [.index "i0"] (T.ref T.insn))
def below : Act cx := .refPart "p" "whole" [.payload "Branch" "c"] (T.ref u64)
#guard below.formedIn element && (element.perform below).WellFormed
#guard sameHeld (contentIn (evalAll cx v (element.perform below)) "p") (contentIn (evalAll cx v (before.perform payload)) "p")

end ElementPayload

/-! ## An element of a run carried round a loop [REF-1, STATE-5]

`x` enters with the run's first element and each iteration binds it to the
second, after a write of the element's `lo`. The header holds `x` as the
iteration's saved reference and takes only the elements' `lo` as changed, so
their `hi` is the entering one. The provisional rows make arrays of integers
alone, so the states are built here by their acts. -/
namespace CarriedElement

open EqualExtents

def pairs (los his : List Int) : Owned := .agg false 0 (Parts.ofList [some (u 2), some (u 2), some (u 0),
  some (.agg false 0 (Parts.ofList ((los.zip his).map fun (lo, hi) => some (pairV lo hi 0))))])
def seed : Cx := ({} : Cx).applyAll
  [.lit "data" (pairs [1, 1] [2, 4]) (T.arr T.pair), .declare "xs" "xs" "data" "xs0",
   .lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "i2" (u 2) u64, .lit "nine" (u 9) u64,
   .formRange "part" "size" "xs" [] (T.ref (T.arr T.pair)) (slice "i0" "i2") (lit 2),
   .refPart "first" "part" [.index "i0"] (T.ref T.pair), .refPart "second" "part" [.index "i1"] (T.ref T.pair),
   .declare "x" "x" "first" "x0"]
def loop (changed : SPath) : HeaderInfo :=
  { name := "H", writes := [("xs", { path := changed }), ("x", { path := [] })], summaries := [("x", locationsOf seed "x")] }
def h := loop [.index "*", .field "lo"]
def hdr := header cx never seed h
def body : List (Act cx) :=
  [.through (h.summaryName "x") [.field "lo"] (.value "nine") "put", .write "x" [] (.value "second") "next"]
def back := hdr.applyAll body

/-- The header's arrival after `n` iterations. -/
def visit (n : Nat) : ArrivalAt cx :=
  { arriveCx [("xs", .owned (pairs [if n == 0 then 1 else 9, if n < 2 then 1 else 9] [2, 4])),
              ("x", .ref (slot (if n == 0 then 0 else 1)))] with
    history := ["part", "first", "second", "x"].map rootOf }
def valued (h : HeaderInfo) (back : Cx) : Nat → SValuation
  | 0 => h.atArrival seed seed (visit 0) (val (visit 0) [] [("part", .range (pl "xs").run [slot 0, slot 1])]) (fun _ => none)
  | n + 1 => h.atArrival seed back (visit (n + 1)) (valued h back n) (fun _ => none)

#guard h.summaries == [("x", [{ root := "xs", steps := [.run .range, .place (.index "*")] }])] && settledAt h back
#guard seed.WellFormed && h.formedIn seed [back] && hdr.WellFormed && hdr.actsFormed body && back.WellFormed
#guard [0, 1, 2].all fun n => summaryHolds seed h (valued h back n) (visit n) && covers hdr (visit n) (valued h back n)
#guard [0, 1].all fun n => covers back (visit (n + 1)) (valued h back n)

/-- What the header's version of the array holds where the valuation gives it
a value of its own with other fields throughout. -/
def content (h : HeaderInfo) : Option Owned :=
  let w := (valued h back 0).supply [("H xs", some (.owned (pairs [7, 8] [5, 6])))]
  contentValue (evalAll cx w (header cx never seed h)) "H xs"
def words (h : HeaderInfo) (field : Nat) : List (Option Owned) :=
  [0, 1].map fun i => (content h).bind (·.at? [Layout.slots, i, field])

#guard words h 0 == [some (u 7), some (u 8)] && words h 1 == [some (u 2), some (u 4)]
-- With the whole elements taken as changed, `hi` is the header's own.
#guard words (loop [.index "*"]) 1 == [some (u 5), some (u 6)]
-- The write of `lo` left out: the arrival after an iteration is not covered.
#guard
  let other := loop [.index "*", .field "hi"]
  covers (header cx never seed other) (visit 0) (valued other back 0) &&
    !covers (header cx never seed other) (visit 1) (valued other back 1)

end CarriedElement

/-! ## The measures a window stores [WIN-1, OP-15]

A version's read gives each measure the word that stores it, and two reads
of one measure of one version are one value. -/
namespace StoredMeasures

open EqualExtents

def words (t : T) (m : String) (w : Owned) : Option Int := do
  guard (t == T.wordStorage)
  let i ← ["len", "cap", "head"].findIdx? (· == m)
  let some (.int 64 false n) := w.at? [i] | none
  return n
def setting : StateSetting := { cx with measure := words }
def window : Owned := .agg false 0 (Parts.ofList [some (u 2), some (u 3), some (u 1), some (projV [3, 7])])
def st : State setting := ({} : State setting).applyAll
  [.lit "data" window T.wordStorage, .declare "xs" "xs" "data" "xs0", .measureAt "n" "xs" [] "len", .measureAt "m" "xs" [] "cap",
   .measureAt "k" "xs" [] "head", .measureAt "j" "xs" [] "len"]
def v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun r => some (pl r) }
def content (x : String) := contentIn (evalAll setting v st) (st.canon x)

#guard st.WellFormed && sameHeld (content "n") (some (o 2)) && sameHeld (content "m") (some (o 3)) && sameHeld (content "k") (some (o 1))
#guard st.canon "j" == st.canon "n" && st.canon "m" != st.canon "n"
-- After a write of the window another read is another value.
def later := st.applyAll [.lit "new" window T.wordStorage, .write "xs" [] (.value "new") "xs1", .measureAt "l" "xs" [] "len"]
#guard later.WellFormed && later.canon "l" != later.canon "n"

/-! Where a function's row names only one measure of what its parameter `p`
refers to, that measure is read through a reference value, and neither the
whole value nor another measure is [EFF-1, STATE-6]. -/

def named (path : SPath) : StateSetting :=
  { setting with
    rowPaths := fun _ x => if x == "p" then [{ path, selection := .measure "len" }] else []
    payloadField := fun (t : T) v f => if t == T.insn && v == "Branch" && f == "t" then some (0, T.wordStorage) else tPayloadField t v f }
def entered (path : SPath) (ty : T) : State (named path) :=
  stateAtEntry (named path) { fn := "f", params := [("p", T.ref ty, true)], ctx := {}
                              contract := { params := ["p"], result := "result", requires := [], ensures := [] } }
def ofLen {path : SPath} (ref m : String) : Act (named path) := .measureThrough "n" ref [] m
def held {path : SPath} (st : State (named path)) (w : Owned) (x : String) : Option Held :=
  contentIn (evalAll (named path) { v with base := fun y => if y == entryVerName "p^" then some w else none } st) (st.canon x)

def whole := entered [] T.wordStorage
#guard whole.WellFormed && (ofLen "&p" "len").formedIn whole && !(ofLen "&p" "cap").formedIn whole
#guard !(Act.readThrough "w" "&p" []).formedIn whole
#guard (whole.perform (ofLen "&p" "len")).WellFormed && sameHeld (held (whole.perform (ofLen "&p" "len")) window "n") (some (o 2))
-- The same length read twice is one value, and one read after a write another.
def twice := whole.applyAll [ofLen "&p" "len", .measureThrough "again" "&p" [] "len", .lit "new" window T.wordStorage,
  .write "p^" [] (.value "new") "p1", .measureThrough "after" "&p" [] "len"]
#guard twice.WellFormed && twice.canon "again" == twice.canon "n" && twice.canon "after" != twice.canon "n"

-- A payload binder's reference to a stored part, of which only the length is known.
def payloadPath : SPath := [.payload "Branch" "t"]
def bound := (entered payloadPath T.insn).perform (.refPart "c" "&p" payloadPath (T.ref T.wordStorage))
#guard bound.WellFormed && (ofLen "c" "len").formedIn bound && !(ofLen "c" "cap").formedIn bound
#guard !(Act.readThrough "w" "c" []).formedIn bound && (bound.perform (ofLen "c" "len")).WellFormed
#guard sameHeld (held (bound.perform (ofLen "c" "len")) (.agg true 1 (Parts.ofList [some window, some (u 6)])) "n") (some (o 2))

end StoredMeasures

/-! ## A root name without a version, and a value used as a version -/
namespace MissingVersion

def missing := ({} : St).setRoot "r" "old"
def wrong := missing.addValue "old" .own u64
def good := missing.addNode "old" (.ver .base) u64
def write : Act stSetting := .write "r" [] .effect "w"
def load : Act stSetting := .read "x" "r" []
def loop : HeaderInfo := { name := "L", writes := [("r", { path := [] })] }
def before := arrive []
def after : ArrivalAt stSetting := { before with store := storeOf [("r", o 1)] }

#guard !missing.WellFormed && covered missing before (witness before [])
#guard !wrong.WellFormed && good.WellFormed
#guard placeUnder stSetting missing (witness before []) "r" [] == some (pl "r")
#guard !covered (missing.perform write) after (witness before [] [("w", o 1)])
#guard write.formedIn good && load.formedIn good && loop.formedIn good []
#guard !write.formedIn missing
#guard !load.formedIn missing
#guard !loop.formedIn missing []
#guard !storeTyped stSetting (missing.perform write) after
#guard storeTyped stSetting (good.perform write) after
#guard !write.formedIn wrong && !load.formedIn wrong && !loop.formedIn wrong []
#guard !EqualExtents.viaRef.formedIn (EqualExtents.refState.setRoot "xs" "gone")
#guard !OverlappingActuals.nested.formedIn ((OverlappingActuals.before false).setRoot "q^" "gone")

end MissingVersion

/-! ## A reborrow's result type must describe the path it selects -/
namespace TargetType

open EqualExtents

def wholeRef (ty : T) (extent : Option Term) : Act cx := .form "ref" "xs" [] ty extent

#guard (wholeRef refTy none).formedIn base && (wholeRef refTy (some (lit 2))).formedIn base
#guard !(wholeRef (T.ref u64) none).formedIn base
#guard !(wholeRef (T.ref u64) (some (lit 2))).formedIn base
#guard !(wholeRef u64 none).formedIn base
#guard !(.refPart "p" "r" [.payload "Branch" "t"] refTy : Act cx).formedIn insnRef
#guard !(.formRange "r" "size" "xs" [] (T.ref (T.arr u8)) left (lit 1) : Act cx).formedIn operands

-- A known read and a through write still need the current binding's
-- validity, even when the selected address and value have not changed.
#guard [false, true].all fun r =>
  let st := OverlappingActuals.before r
  let a := OverlappingActuals.a r
  let v := OverlappingActuals.v r
  let invalid := { a with history := [rootOf "p"] }
  st.versionRead "q^" [] && formalValid st a "q^" && !formalValid st invalid "q^" &&
    referenceValid st a v "&q" && !referenceValid st invalid v "&q"

end TargetType

/-! ## REF-1 and STATE-5. One summary for a rebound reference -/
namespace ReboundSummary

def entering : Cx := EqualExtents.base.applyAll
  [.lit "i" (u 0) u64, .lit "j" (u 1) u64,
   .form "first" "xs" [.index "i"] (T.ref u64) none, .declare "r" "r" "first" "binding"]
-- The branch before the loop leaves `r` at slot 0 or moves it to `index`.
def armsBy (st : Cx) (index : String) : List Cx :=
  [st, st.applyAll [.form "other" "xs" [.index index] (T.ref u64) none, .write "r" [] (.value "other") "moved"]]
def joinedBy (st : Cx) (index : String) : Cx := join cx "choice" st (armsBy st index)
def joined := joinedBy entering "j"
def loop : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })], summaries := [("r", [elementOf "xs"])] }
def onlySummary : HeaderInfo := { loop with writes := [] }
def atSlot (i : Nat) : ArrivalAt cx :=
  { arriveCx [("xs", .owned EqualExtents.xs), ("r", .ref (EqualExtents.slot i))] [("choice", i)]
    with entry := EqualExtents.a.entry, history := [rootOf "r"] }

def offsetAt (h : HeaderInfo) (i : Nat) (key : String) : Option Held :=
  if (h.indexPath "r" "xs" [.index "i"]).subscripts == [key] then some (o i) else none

/-- The arrival after arm `i`, at the state joined there. -/
def atChoice (st : Cx) (h : HeaderInfo) (i : Nat) :=
  h.atArrival st st (atSlot i) (val (atSlot i) []) (offsetAt h i)

#guard entering.WellFormed && covers entering (atSlot 0) (val (atSlot 0) [])
#guard joinFormed "choice" entering (armsBy entering "j") && joined.WellFormed
#guard locationsOf joined "r" == [elementOf "xs"]
#guard [0, 1].all fun i => summaryHolds joined loop (atChoice joined loop i) (atSlot i)
#guard !summaryHolds joined loop (atChoice joined loop 0) (atSlot 1)
-- The header's subscript takes the value the incoming reference has.
#guard [0, 1].all fun i => loop.indices.length == 1 && loop.indices.all fun key =>
  sameHeld (loop.indexValues joined (val (atSlot i) []) key) (some (o i))
#guard onlySummary.formedIn joined [joined] && !onlySummary.replacesBinding "xs"
#guard onlySummary.replacesBinding "r"
#guard loop.formedIn joined [joined]
#guard !({ onlySummary with summaries := loop.summaries ++ loop.summaries }).formedIn joined []
#guard match (headerValues cx never joined loop).node? "H r" with
  | some ⟨_, .ver (.value x), _⟩ => x == loop.summaryName "r"
  | _ => false
#guard [0, 1].all fun i => covers (header cx never joined loop) (atSlot i) (atChoice joined loop i)

-- A holder has one location for a root. Another place below the root makes
-- it a known prefix.
def anywhere : HeaderLoc := { root := "xs", steps := [], cover := true }
#guard !({ loop with summaries := [("r", [elementOf "xs", anywhere])] }).formedIn joined []
#guard joinLoc [elementOf "xs"] { root := "xs", steps := [] } == [anywhere]
#guard joinLoc [elementOf "xs"] (elementOf "xs") == [elementOf "xs"]
#guard joinLoc [elementOf "xs"] (elementOf "ys") == [elementOf "xs", elementOf "ys"]

-- An alias in the incoming subscript denotes the same earlier value.
def aliased := joinedBy (entering.alias "offset" "j") "offset"
#guard aliased.WellFormed && loop.formedIn aliased [] && (header cx never aliased loop).WellFormed
#guard summaryHolds aliased loop (atChoice aliased loop 1) (atSlot 1)
#guard covers (header cx never aliased loop) (atSlot 1) (atChoice aliased loop 1)

def sliced := (EqualExtents.operands.alias "begin" "i1").applyAll
  [EqualExtents.formSlice (EqualExtents.slice "begin" "i2") 1, .declare "r" "r" "r" "binding"]
#guard sliced.WellFormed && locationsOf sliced "r" == [runOf "xs"] && CaptureStep.loop.formedIn sliced []
#guard (header cx never sliced CaptureStep.loop).WellFormed

end ReboundSummary

/-! ## REF-1, STATE-5. Rebinding without a branch

The body always installs the second reference. No choice, placement
or entering operand changes between the two visits to the header. -/
namespace ConsecutiveVisits

open ReboundSummary

def atHead (i : Nat) : ArrivalAt cx :=
  { atSlot i with took := fun _ => none }
def info : HeaderInfo := loop
def start := header cx never entering info
def rebind : Act cx := .write "r" [] (.value "second") "next"
def rhs := start.perform (.form "second" "xs" [.index "j"] (T.ref u64) none)
def back := rhs.perform rebind
def supplied (i : Nat) :=
  info.atArrival entering (if i == 0 then entering else back)
    (atHead i) (val (atHead 0) []) (offsetAt info i)

-- The choice of this visit holds this visit's reference. The previous
-- one's, or none, does not do, and neither does another offset or a value
-- of another type.
#guard [some (.ref (EqualExtents.slot 0)), none].all fun held =>
  !summaryHolds entering info ((supplied 1).supply [(info.choiceName "r" "xs", held)]) (atHead 1)
#guard !summaryHolds entering info (info.withSummaries back (atHead 1) (val (atHead 0) [])) (atHead 1)
#guard !summaryHolds entering info
  (info.atArrival entering back (atHead 1) (val (atHead 0) []) (offsetAt info 0)) (atHead 1)
#guard !summaryHolds entering info
  (info.atArrival entering back (atHead 1) (val (atHead 0) []) (fun _ => some (.owned (.int 8 true 1)))) (atHead 1)

#guard entering.joins.isEmpty && covers entering (atHead 0) (val (atHead 0) [])
#guard rebind.formedIn rhs && back.WellFormed && covers back (atHead 1) (supplied 0)
#guard info.formedIn entering [back] && start.WellFormed && start.joins.isEmpty
#guard entering.nodes.all fun n =>
  sameHeld (contentIn (evalAll cx (supplied 0) entering) n.name)
    (contentIn (evalAll cx (supplied 1) entering) n.name)
#guard [0, 1].all fun i =>
  sameHeld ((supplied i).own (info.summaryName "r")) ((atHead i).store.get? (pl "r"))
#guard summaryHolds entering info (supplied 0) (atHead 0) && covers start (atHead 0) (supplied 0)
#guard summaryHolds entering info (supplied 1) (atHead 1)
#guard covers start (atHead 1) (supplied 1)
#guard !summaryHolds entering info (supplied 0) (atHead 1)
#guard !summaryHolds entering info (supplied 2) (atHead 2)
#guard settledAt info back

-- A write through the current reference changes just the selected slot.
def update : Act cx := .through (info.summaryName "r") [] (.value "j") "updated"
#guard update.formedIn start
#guard [0, 1].all fun i =>
  let out := start.perform update
  let expected := if i == 0 then arrV [1, 7] else arrV [3, 1]
  (out.rootVer "xs").any fun ver =>
    sameHeld (contentIn (evalAll cx (supplied i) out) ver) (some (.owned expected))

end ConsecutiveVisits

/-! ## REF-1. One static shape with a selector computed inside the loop -/
namespace ReboundOffset

open ConsecutiveVisits

def seed := EqualExtents.base.applyAll
  [.lit "i" (u 0) u64, .form "first" "xs" [.index "i"] (T.ref u64) none,
   .declare "r" "r" "first" "binding"]
def shape : HeaderInfo := info
def hdr := header cx never seed shape
def body : List (Act cx) :=
  [.lit "step" (u 1) u64, .row "offset" "+" ["i", "step"] u64,
   .form "second" "xs" [.index "offset"] (T.ref u64) none, rebind]
def nextInput := hdr.applyAll body
def witnessAt (i : Nat) :=
  shape.atArrival seed (if i == 0 then seed else nextInput)
    (atHead i) (val (atHead 0) []) (ReboundSummary.offsetAt shape i)
def storeZero : Act cx := .through (shape.summaryName "r") [] (.value "i") "store"

#guard seed.WellFormed && !seed.has "offset" && covers seed (atHead 0) (val (atHead 0) [])
#guard hdr.actsFormed body && nextInput.WellFormed && shape.formedIn seed [nextInput]
#guard covers nextInput (atHead 1) (witnessAt 0) && storeZero.formedIn hdr
#guard [0, 1].all fun i =>
  summaryHolds seed shape (witnessAt i) (atHead i) && covers hdr (atHead i) (witnessAt i)
#guard [0, 1].all fun i =>
  let (st, m) := hdr.valuesFor ["r"]
  (m.deref "r").any fun x =>
    sameHeld (contentIn (evalAll cx (witnessAt i) st) x) (some (o (if i == 0 then 3 else 7)))
#guard [0, 1].all fun i =>
  let st := hdr.perform storeZero
  let expected := if i == 0 then arrV [0, 7] else arrV [3, 0]
  (st.rootVer "xs").any fun ver =>
    sameHeld (contentIn (evalAll cx (witnessAt i) st) ver) (some (.owned expected))

end ReboundOffset

/-! ## STATE-5. The body replaces the backing array before rebinding

Index one is already a value on entry, but only the replacement has
that slot. Keep the original array and reference in the same memo. -/
namespace ReplacedBacking

open ConsecutiveVisits

def seed : Cx := ({} : Cx).applyAll
  [.lit "arr" (arrV [3]) (T.arr u64), .declare "xs" "xs" "arr" "xs0",
   .lit "i" (u 0) u64, .lit "j" (u 1) u64,
   .form "first" "xs" [.index "i"] (T.ref u64) none, .declare "r" "r" "first" "binding"]
def loopInfo := { ReboundOffset.shape with writes := [("xs", { path := [] }), ("r", { path := [] })] }
def hdr := header cx never seed loopInfo
def body : List (Act cx) :=
  [.lit "larger" EqualExtents.xs (T.arr u64), .write "xs" [] (.value "larger") "xs1",
   .form "second" "xs" [.index "j"] (T.ref u64) none, rebind]
def nextInput := hdr.applyAll body
def initial : ArrivalAt cx :=
  { arriveCx [("xs", .owned (arrV [3])), ("r", .ref EqualExtents.p0)] with history := [rootOf "r"] }
def later : ArrivalAt cx := { atHead 1 with entry := initial.entry }
def witnessAt (a : ArrivalAt cx) (i : Nat) :=
  loopInfo.atArrival seed (if i == 0 then seed else nextInput)
    a (val initial []) (ReboundSummary.offsetAt loopInfo i)
def w := witnessAt later 1

#guard seed.WellFormed && covers seed initial (val initial []) && hdr.actsFormed body
#guard nextInput.WellFormed && loopInfo.formedIn seed [nextInput] && covers nextInput later (witnessAt initial 0)
#guard covers hdr initial (witnessAt initial 0)
#guard !summaryHolds seed loopInfo (witnessAt initial 1) initial
#guard (placeUnder cx hdr (witnessAt initial 0) "xs" [.index "j"]).isNone
#guard placeUnder cx hdr w "xs" [.index "j"] == some EqualExtents.p1
#guard sameHeld (contentIn (evalAll cx w hdr) "xs0") (some (.owned (arrV [3]))) &&
  sameHeld (contentIn (evalAll cx w hdr) "first") (some (.ref EqualExtents.p0))
#guard summaryHolds seed loopInfo w later && covers hdr later w
#guard
  let (st, m) := hdr.valuesFor ["r"]
  (m.deref "r").any fun x => sameHeld (contentIn (evalAll cx w st) x) (some (o 7))
#guard
  let st := hdr.perform ReboundOffset.storeZero
  (st.rootVer "xs").any fun ver =>
    sameHeld (contentIn (evalAll cx w st) ver) (some (.owned (arrV [3, 0])))

end ReplacedBacking

/-! ## A holder's choice is distinct from its physical address -/
namespace SameAddress

def p : HeaderLoc := { root := "p^", steps := [] }
def q : HeaderLoc := { root := "q^", steps := [] }
def seed := (entryRoots cx (sigOf [("p", T.ref u64, true), ("q", T.ref u64, true)])).perform
  (.declare "r" "r" "&p" "binding")
def h : HeaderInfo := { name := "H", writes := [("r", { path := [] })], summaries := [("r", [p, q])] }
def hdr := header cx never seed h
def rebind : Act cx := .write "r" [] (.value "&q") "next"
def back := hdr.perform rebind
def a : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "x")), ("q", .ref (pl "x")), ("r", .ref (pl "x")), ("x", o 7)]
      [] [("p^", "x"), ("q^", "x")] with history := ["p", "q", "r"].map rootOf }
def v := val a [("entry p^", u 7), ("entry q^", u 7)]
def first := h.withSummaries seed a v
def later := h.withSummaries back a first
def chosen (st : Cx) (ref : String) (w : SValuation) :=
  ((st.targetsOf st.nodes.length ref).filter (RefTarget.selected w (evalAll cx w st))).map (·.root)

#guard ComparedPart.compatible { argument := "p", place := pl "x", writes := false }
  { argument := "q", place := pl "x", writes := false }
#guard seed.WellFormed && covers seed a v && rebind.formedIn hdr && h.formedIn seed [back]
#guard covers back a first && chosen seed "binding" v == ["p^"] && chosen back "next" first == ["q^"]
#guard summaryHolds seed h first a && chosen hdr "H r" first == ["p^"]
#guard summaryHolds seed h later a && chosen hdr "H r" later == ["q^"]
#guard
  let swapped := { h with summaries := [("r", [q, p])] }
  summaryHolds seed swapped later a && chosen (header cx never seed swapped) "H r" later == ["q^"]

end SameAddress

/-! ## An ordered capture rebound to another descriptor -/
namespace RangeChoice

open EqualExtents

def seed := operands.applyAll
  [.lit "dataY" (storage 8) T.wordStorage, .declare "ys" "ys" "dataY" "ys0",
   .formRange "fromX" "nx" "xs" [] refTy right (lit 1),
   .formRange "fromY" "ny" "ys" [] refTy right (lit 1),
   .declare "r" "r" "fromX" "binding", .lit "nine" (u 9) u64]
def h : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })], summaries := [("r", [runOf "xs", runOf "ys"])] }
def hdr := header cx never seed h
def rebind : Act cx := .write "r" [] (.value "fromY") "next"
def back := hdr.perform rebind
def cap (r : String) (indices : List Nat := [1]) : Held :=
  .range (pl r).run (indices.map fun i => (pl r).below [Layout.slots, i])
def visit (held : Held) : ArrivalAt cx :=
  { arriveCx [("xs", .owned (storage 7)), ("ys", .owned (storage 8)), ("r", held)] with
    history := [rootOf "r"] }
def v := val (visit (cap "xs")) [] [("fromX", cap "xs"), ("fromY", cap "ys"), ("nx", o 1), ("ny", o 1)]
def witness (r : String) :=
  h.withSummaries (if r == "xs" then seed else back) (visit (cap r)) v
def storeNine : Act cx := .through "H r summary" [.index "i0"] (.value "nine") "put"

#guard seed.WellFormed && covers seed (visit (cap "xs")) v && rebind.formedIn hdr &&
  h.formedIn seed [back] && storeNine.formedIn hdr && covers back (visit (cap "ys")) (witness "xs")
#guard ["xs", "ys"].all fun r =>
  summaryHolds seed h (witness r) (visit (cap r)) &&
    SameAddress.chosen hdr "H r" (witness r) == [r] && covers hdr (visit (cap r)) (witness r)
#guard ["xs", "ys"].all fun r =>
  let (st, m) := hdr.valuesFor ["r"]
  let w := (witness r).supply (m.batch cx (pointFrame cx hdr (witness r) (visit (cap r))))
  sameHeld ((m.deref "r").bind (contentIn (evalAll cx w st))) (some (.owned (projV [if r == "xs" then 7 else 8])))
#guard ["xs", "ys"].all fun r =>
  let st := hdr.perform storeNine
  let read := fun x => (st.rootVer x).bind (contentIn (evalAll cx (witness r) st))
  sameHeld (read "xs") (some (.owned (storage (if r == "xs" then 9 else 7)))) &&
    sameHeld (read "ys") (some (.owned (storage (if r == "ys" then 9 else 8))))

-- Each root can also have several shapes with a shared prefix. Rebinding
-- from xs to ys must then still select just the latter root on the next visit.
#guard
  let ls := ["xs", "ys"].map fun r => { runOf r with cover := true }
  let head := { h with summaries := [("r", ls)] }
  let st := header cx never seed head
  let next := st.perform rebind
  let start := head.withSummaries seed (visit (cap "xs")) v
  let finish := head.withSummaries next (visit (cap "ys")) v
  head.formedIn seed [next] && rebind.formedIn st &&
    covers st (visit (cap "xs")) start && covers next (visit (cap "ys")) start &&
    summaryHolds seed head finish (visit (cap "ys")) && covers st (visit (cap "ys")) finish &&
    SameAddress.chosen st "H r" finish == ["ys"]

-- The choice of `xs` holds the holder's own run, and that run lies in `xs`
-- and names a slot once.
def saves (choice held : Held) : Bool :=
  let one := { h with summaries := [("r", [runOf "xs"])] }
  let a := visit held
  summaryHolds seed one ((one.withSummaries seed a v).supply [(one.choiceName "r" "xs", some choice)]) a
#guard [[0], [1], [0, 1]].all fun is => saves (cap "xs" is) (cap "xs" is)
#guard !saves (cap "xs" [1]) (cap "xs" [0]) && !saves (cap "xs" [0, 1]) (cap "xs" [0])
#guard !saves (cap "ys") (cap "ys") && !saves (cap "xs" [0, 0]) (cap "xs" [0, 0])

end RangeChoice

/-! ## A stale binding can reach a header without granting access -/
namespace ExpiredHolder

open ConsecutiveVisits
def seed := ReboundSummary.entering
def h := ReplacedBacking.loopInfo
def hdr := header cx never seed h
def before : ArrivalAt cx := { atHead 0 with history := [rootOf "r"] }
def body : List (Act cx) :=
  [.form "second" "xs" [.index "j"] (T.ref u64) none, rebind,
   .lit "short" (arrV [3]) (T.arr u64), .write "xs" [] (.value "short") "shortened"]
def back := hdr.applyAll body
def stale : ArrivalAt cx :=
  { before with history := [], store := storeOf [("xs", .owned (arrV [3])), ("r", .ref EqualExtents.p1)] }
def first := h.atArrival seed seed before (val before []) (ReboundSummary.offsetAt h 0)
def expired := h.atArrival seed back stale first (ReboundSummary.offsetAt h 1)
def fresh : ArrivalAt cx :=
  { stale with history := [rootOf "r"], store := storeOf [("xs", .owned (arrV [3])), ("r", .ref EqualExtents.p0)] }
def repaired := hdr.applyAll [.form "new" "xs" [.index "i"] (T.ref u64) none,
  .write "r" [] (.value "new") "repaired"]
def again := h.atArrival seed repaired fresh expired (ReboundSummary.offsetAt h 0)

#guard h.formedIn seed [back] && hdr.actsFormed body && covers hdr before first && covers back stale first
#guard summaryHolds seed h expired stale && covers hdr stale expired &&
  sameHeld (contentIn (evalAll cx expired hdr) "H r") (some (.ref EqualExtents.p1))
#guard !referenceValid hdr stale expired "H r summary" &&
  (SameAddress.chosen hdr "H r" expired).isEmpty &&
  (hdr.targetsOf hdr.nodes.length "H r").all fun t =>
    (throughPlace cx hdr expired stale.store "H r summary" t []).isNone
#guard !summaryHolds seed h expired { stale with history := [rootOf "r"] }
#guard covers repaired fresh expired && summaryHolds seed h again fresh && covers hdr fresh again &&
  referenceValid hdr fresh again "H r summary" && SameAddress.chosen hdr "H r" again == ["xs"]

-- The old slot may still be addressable. No observation or update
-- follows from that coincidence after validity ends.
def dead : ArrivalAt cx := { before with history := [] }
def retained := h.atArrival seed seed dead first (ReboundSummary.offsetAt h 0)
#guard summaryHolds seed h retained dead && covers hdr dead retained
#guard
  let (st, m) := hdr.valuesFor ["r"]
  let w := retained.supply (m.batch cx (pointFrame cx hdr retained dead))
  ((m.deref "r").bind (contentIn (evalAll cx w st))).isNone
#guard
  let st := hdr.perform update
  sameHeld ((st.rootVer "xs").bind (contentIn (evalAll cx retained st)))
    (some (.owned EqualExtents.xs))

end ExpiredHolder

/-! ## REF-1. The body supplies new endpoints for one entering shape -/
namespace ReboundRange

open EqualExtents

def seed := named left
def h : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })], summaries := [("r", [runOf "xs"])] }
def hdr := header cx never seed h
def wide := slice "i0" "upper"
def body : List (Act cx) :=
  [.row "upper" "+" ["i1", "i1"] u64, .formRange "wide" "count" "xs" [] refTy wide (lit 2),
   .write "r" [] (.value "wide") "next"]
def back := hdr.applyAll body
def start := RangeChoice.cap "xs" [0]
def finish := RangeChoice.cap "xs" [0, 1]
def visit (held : Held) : ArrivalAt cx :=
  { machine with store := storeOf [("xs", .owned (storage 7)), ("r", held)] }
def v := witnessFor [slot 0] 1
def first := h.withSummaries seed (visit start) v
def arrived := first.supply [("wide", some finish), ("count", some (o 2))]
def later := h.withSummaries back (visit finish) arrived

#guard !seed.has "upper" && h.formedIn seed [back] && hdr.actsFormed body && back.WellFormed
#guard covers seed (visit start) v && summaryHolds seed h first (visit start) &&
  covers hdr (visit start) first && covers back (visit finish) arrived
#guard rangeAt cx (hdr.perform (.row "upper" "+" ["i1", "i1"] u64)) arrived (visit start)
  "wide" "xs" [] refTy wide (lit 2)
#guard summaryHolds seed h later (visit finish) && covers hdr (visit finish) later
#guard SameAddress.chosen hdr "H r" later == ["xs"] &&
  mappedAt hdr later 2 (len (deref "r")) && mappedAt hdr later 7 (atOffset 1)
#guard !summaryHolds seed h (h.withSummaries back (visit start) arrived) (visit start)
-- The header has no endpoint of its own for the run: its target names the
-- saved reference alone.
#guard (hdr.targetsOf hdr.nodes.length "H r").map (fun t => (t.root, t.path, t.capture, t.operands)) ==
  [("xs", [], .saved (runOf "xs"), [h.choiceName "r" "xs"])]
#guard settledAt h back

end ReboundRange

/-! ## REF-1. Each range step contributes to the shape -/
namespace SlicePositions

open EqualExtents

-- All four selections reach slot 1. Their resolved paths have one,
-- two, two and three range steps respectively.
def cut (name : String) (c : Capture) (size : Int := 1) : Act cx :=
  .formRange name (name ++ " len") "xs" [] refTy c (lit size)
def childOf (p : String) := slice "i0" "i1" (some p)
def acts : List (Act cx) :=
  [cut "p" right, .declare "p" "p" "p" "p0",
   cut "q" whole 2, cut "viaP" (childOf "p"), cut "viaQ" (slice "i1" "i2" (some "q")),
   cut "deeper" (childOf "viaP"), .declare "r" "r" "p" "r0"]
def seed := operands.applyAll acts
def locs (names : List String) : List HeaderLoc :=
  (names.flatMap seed.allLocations).foldl joinLoc []
def info (names : List String) : HeaderInfo :=
  { name := "H", writes := [("r", { path := [] })], summaries := [("r", locs names)] }
def runs (n : Nat) : HeaderLoc := { runOf "xs" with steps := List.replicate n (.run .range) }
def below (n : Nat) : HeaderLoc := { runs n with cover := true }

def h := info ["p", "viaP", "viaQ", "deeper"]
def hdr := header cx never seed h
def bind : Act cx := .write "r" [] (.value "viaP") "next"
def back := hdr.perform bind
def held := RangeChoice.cap "xs" [1]
def a : ArrivalAt cx :=
  { arriveCx [("xs", .owned (storage 7)), ("p", held), ("r", held)] with history := [rootOf "p", rootOf "r"] }
def v := val a [] [("p", held), ("p len", o 1), ("q", RangeChoice.cap "xs" [0, 1]), ("q len", o 2),
  ("viaP", held), ("viaP len", o 1), ("viaQ", held), ("viaQ len", o 1),
  ("deeper", held), ("deeper len", o 1)]
def first := h.withSummaries seed a v
def later := h.withSummaries back a first

#guard operands.actsFormed acts && seed.WellFormed && h.formedIn seed [back] && hdr.WellFormed &&
  bind.formedIn hdr && covers seed a v && covers back a first
#guard summaryHolds seed h first a && summaryHolds seed h later a && covers hdr a later
-- Two and three range steps are other shapes than one, so the header knows
-- the run of `p` as a prefix. Two slices of two steps have one shape.
#guard locs ["p"] == [runs 1] && locs ["viaP"] == [runs 2] && locs ["viaQ"] == [runs 2] &&
  locs ["deeper"] == [runs 3]
#guard locs ["viaP", "viaQ"] == [runs 2] && locs ["deeper", "viaP"] == [below 2]
#guard h.summaries == [("r", [below 1])] && settledAt h back

-- Another slice through the outer header is at or below the prefix that
-- header has.
def again := cut "again" (childOf (h.summaryName "r"))
def innerSeed := hdr.applyAll [again, .write "r" [] (.value "again") "inner r"]
def inner : HeaderInfo :=
  { name := "I", writes := [], summaries := [("r", locationsOf innerSeed "r")] }
def innerInput (w : SValuation) :=
  inner.withSummaries innerSeed a (w.supply [("again", some held), ("again len", some (o 1))])
#guard again.formedIn hdr && inner.formedIn innerSeed [] &&
  summaryHolds innerSeed inner (innerInput first) a && summaryHolds innerSeed inner (innerInput later) a
#guard inner.summaries == [("r", [below 1])]

-- A value with no reference path cannot serve as the parent, and a holder
-- without a location is not summarized.
#guard !(cut "bad" (childOf "i1")).formedIn seed
#guard !({ h with summaries := [("r", [])] }).formedIn seed []

end SlicePositions

/-! ## REF-1. A back edge can slice the same range on every visit -/
namespace SelfSlice

open SlicePositions

-- The holder is at or below the first run, the empty range included.
def h := SlicePositions.h
def hdr := SlicePositions.hdr
def first := SlicePositions.first
def emptyRange := RangeChoice.cap "xs" []
def after : ArrivalAt cx :=
  { a with store := storeOf [("xs", .owned (EqualExtents.storage 7)), ("p", held), ("r", emptyRange)] }
def part (hi : String) := EqualExtents.slice "i0" hi (some (h.summaryName "r"))
def body (hi : String) : List (Act cx) :=
  [cut "nextSlice" (part hi) 0, .write "r" [] (.value "nextSlice") "rebound"]
def edge := hdr.applyAll (body "i0")
def supplied (w : SValuation) :=
  w.supply [("nextSlice", some emptyRange), ("nextSlice len", some (o 0))]
def forms (w : SValuation) (start : ArrivalAt cx) :=
  rangeAt cx hdr (supplied w) start "nextSlice" "xs" [] EqualExtents.refTy (part "i0") (lit 0) &&
    covers edge after (supplied w)
def step (w : SValuation) := h.withSummaries edge after (supplied w)
def arrives (w : SValuation) :=
  summaryHolds seed h w after && covers hdr after w && SameAddress.chosen hdr "H r" w == ["xs"]

-- A single entering slice [0..1] already needs a descendant on
-- the very first back edge.
def one : HeaderInfo := { ReboundRange.h with summaries := [("r", [below 1])] }
def oneHead := header cx never ReboundRange.seed one
def single := oneHead.applyAll (body "i0")
def singleEnd := ReboundRange.visit emptyRange
def singleInput := supplied (one.withSummaries ReboundRange.seed
  (ReboundRange.visit ReboundRange.start) ReboundRange.v)
#guard one.formedIn ReboundRange.seed [single] && oneHead.actsFormed (body "i0") &&
  covers single singleEnd singleInput && rangeAt cx oneHead singleInput
    (ReboundRange.visit ReboundRange.start) "nextSlice" "xs" [] EqualExtents.refTy (part "i0") (lit 0)
#guard summaryHolds ReboundRange.seed one (one.withSummaries single singleEnd singleInput) singleEnd
-- The shape of the entering slice alone is not settled: the back edge
-- brings a run below it.
#guard settledAt one single
#guard !settledAt ReboundRange.h ((header cx never ReboundRange.seed ReboundRange.h).applyAll (body "i0"))

-- Each visit goes one slice deeper, with no more in the header's location.
def once := step first
def twice := step once
def third := step twice
def fourth := step third
#guard h.formedIn seed [edge] && hdr.actsFormed (body "i0") && edge.WellFormed && forms first a
#guard arrives once && forms once after && arrives twice && forms twice after
#guard arrives third
#guard forms third after && arrives fourth
#guard settledAt h edge

-- Slicing past the empty parent or returning a slot for [0..0] is still wrong.
def sliceAt (w : SValuation) (start : ArrivalAt cx) (hi : String) (size : Int) :=
  rangeAt cx hdr w start "nextSlice" "xs" [] EqualExtents.refTy (part hi) (lit size)
#guard !sliceAt (supplied twice) after "i1" 0
#guard
  let wrong := twice.supply [("nextSlice", some held), ("nextSlice len", some (o 1))]
  !sliceAt wrong after "i0" 1 && !sliceAt wrong after "i0" 0

-- A nonempty subrange below the cover still reads and updates the
-- selected slot. A different slot of the same length is inadmissible.
def keep := hdr.applyAll [cut "nextSlice" (part "i1"), .write "r" [] (.value "nextSlice") "rebound"]
def keepInput (w : SValuation) := w.supply [("nextSlice", some held), ("nextSlice len", some (o 1))]
def keepStep (w : SValuation) := h.withSummaries keep a (keepInput w)
def deep := keepStep (keepStep (keepStep first))
#guard settledAt h keep && summaryHolds seed h deep a && summaryHolds seed h (keepStep deep) a
#guard
  let (st, m) := hdr.valuesFor ["r"]
  let w := deep.supply (m.batch cx (pointFrame cx hdr deep a))
  sameHeld ((m.deref "r").bind (contentIn (evalAll cx w st))) (some (.owned (projV [7])))
#guard
  let put : Act cx := .through (h.summaryName "r") [.index "i0"] (.value "i2") "put"
  let st := hdr.perform put
  put.formedIn hdr && sameHeld ((st.rootVer "xs").bind (contentIn (evalAll cx deep st)))
    (some (.owned (EqualExtents.storage 2)))
#guard
  let other := RangeChoice.cap "xs" [0]
  let wrong := (keepInput deep).supply [("nextSlice", some other)]
  sliceAt (keepInput deep) a "i1" 1 && !sliceAt wrong a "i1" 1

end SelfSlice

/-! ## REF-1, STATE-5. Two arms of a branch give one root's location -/
namespace GuardedSlice

open EqualExtents

-- Arm 0 keeps r = p = &xs[0..1]. Arm 1 binds r = &p^[0..0].
-- Both then execute r = &r^[0..0] without changing the earlier join.
def start : List (Act cx) :=
  [SlicePositions.cut "p" left, .declare "p" "p" "p" "p0", .declare "r" "r" "p" "r0"]
def fork := operands.applyAll start
def other : List (Act cx) :=
  [SlicePositions.cut "child" (slice "i0" "i0" (some "p")) 0, .write "r" [] (.value "child") "r1"]
def arms := [fork, fork.applyAll other]
def entering := join cx "J" fork arms
def info (ls : List HeaderLoc) : HeaderInfo := { ReboundRange.h with summaries := [("r", ls)] }
def joined := info (locationsOf entering "r")
def before (i : Nat) : ArrivalAt cx :=
  let r := if i == 0 then ReboundRange.start else SelfSlice.emptyRange
  { arriveCx [("xs", .owned (storage 7)), ("p", ReboundRange.start), ("r", r)] [("J", i)] with
    history := [rootOf "p", rootOf "r"] }
def after (i : Nat) := { before i with store := (before 1).store }
def inputs (i : Nat) :=
  let v := val (before i) [] [("p", ReboundRange.start), ("p len", o 1)]
  if i == 0 then v else v.supply [("child", some SelfSlice.emptyRange), ("child len", some (o 0))]
def first (h : HeaderInfo) (i : Nat) := h.withSummaries entering (before i) (inputs i)
def hdr (h : HeaderInfo) := header cx never entering h
def back (h : HeaderInfo) := (hdr h).applyAll (SelfSlice.body "i0")
def nextVisit (h : HeaderInfo) (i : Nat) :=
  h.withSummaries (back h) (after i) (SelfSlice.supplied (first h i))
def keeps (h : HeaderInfo) (i : Nat) :=
  let w := nextVisit h i
  summaryHolds entering h w (after i) && covers (hdr h) (after i) w && SameAddress.chosen (hdr h) "H r" w == ["xs"]

#guard operands.actsFormed start && fork.actsFormed other && joinFormed "J" fork arms &&
  entering.WellFormed
-- Arm 0 gives a run of `xs` and arm 1 a run of that run.
#guard joined.summaries == [("r", [SlicePositions.below 1])] && settledAt joined (back joined)
#guard
  let h := joined
  h.formedIn entering [back h] && (hdr h).actsFormed (SelfSlice.body "i0") && (back h).WellFormed &&
  [0, 1].all fun i =>
    let w := first h i
    let v := SelfSlice.supplied w
    covers entering (before i) (inputs i) && summaryHolds entering h w (before i) &&
      covers (hdr h) (before i) w && tookKept entering (before i) (after i) &&
      rangeAt cx (hdr h) v (before i) "nextSlice" "xs" [] refTy (SelfSlice.part "i0") (lit 0) &&
      covers (back h) (after i) v
#guard keeps joined 0 && keeps joined 1

-- Move the join one level up the path. The new slice itself has no
-- condition. Its parent has the two paths.
def below : List (Act cx) :=
  [.read "parent" "r" [], SlicePositions.cut "sub" (slice "i0" "i0" (some "parent")) 0,
   .write "r" [] (.value "sub") "r2"]
def nested := entering.applyAll below
def paths := locationsOf nested "r"
def loop := info paths
def headState := header cx never nested loop
def edge := headState.applyAll (SelfSlice.body "i0")
def witness (i : Nat) := (inputs i).supply [("sub", some SelfSlice.emptyRange), ("sub len", some (o 0))]
def initial (i : Nat) := loop.withSummaries nested (after i) (witness i)
#guard entering.actsFormed below && paths == [SlicePositions.below 2] && settledAt loop edge && loop.formedIn nested [edge] &&
  headState.actsFormed (SelfSlice.body "i0") && edge.WellFormed && [0, 1].all fun i =>
    covers nested (after i) (witness i) && summaryHolds nested loop (initial i) (after i) &&
      covers edge (after i) (SelfSlice.supplied (initial i))
#guard [0, 1].all fun i =>
  let w := loop.withSummaries edge (after i) (SelfSlice.supplied (initial i))
  summaryHolds nested loop w (after i) && SameAddress.chosen headState "H r" w == ["xs"]

end GuardedSlice

/-! ## REF-1, REF-4, STATE-5. A slice below an outer header's chosen path -/
namespace NestedSlices

open SlicePositions

-- All three outer paths select xs[1..2]. The inner loop starts with
-- r = &r^[0..1] and repeats that assignment on each back edge.
def deepest := h.withSummaries (hdr.perform (.write "r" [] (.value "deeper") "last")) a first
def loop : HeaderInfo := { inner with writes := [("r", { path := [] })] }
def headState := header cx never innerSeed loop
def part := childOf (loop.summaryName "r")
def body : List (Act cx) := [cut "nextSlice" part, .write "r" [] (.value "nextSlice") "nextInner"]
def edge := headState.applyAll body
def start (w : SValuation) :=
  loop.withSummaries innerSeed a (w.supply [("again", some held), ("again len", some (o 1))])
def step (w : SValuation) := loop.withSummaries edge a (SelfSlice.keepInput w)
def selected (w : SValuation) := SameAddress.chosen headState "I r" w

#guard innerSeed.WellFormed && loop.formedIn innerSeed [edge] && headState.actsFormed body && edge.WellFormed &&
  settledAt loop edge
#guard [first, later, deepest].all fun w =>
  let v := start w
  let input := SelfSlice.keepInput v
  summaryHolds seed h w a && covers hdr a w && covers innerSeed a v &&
    summaryHolds innerSeed loop v a && covers headState a v &&
    selected v == ["xs"] &&
    rangeAt cx headState input a "nextSlice" "xs" [] EqualExtents.refTy part (lit 1) &&
    covers edge a input && covers headState a (step v)

def repeats (w : SValuation) : Bool :=
  let next := step (start w)
  let again := step next
  [next, again].all fun u =>
    summaryHolds innerSeed loop u a && covers headState a u && selected u == ["xs"]
#guard [first, later, deepest].all repeats

-- Keep the outer choice and the binding. Another slot in the inner header's
-- choice, or none, must fail.
#guard [some (RangeChoice.cap "xs" [0]), none].all fun held =>
  let wrong := (start first).supply [(loop.choiceName "r" "xs", held)]
  summaryHolds seed h wrong a && !summaryHolds innerSeed loop wrong a

end NestedSlices

/-! ## REF-1. Both arms slice the same parent at each successive join -/
namespace SharedParents

open EqualExtents

def layer (st : Cx) (j : String) : Cx × Bool :=
  let p := j ++ "p"
  let size := j ++ "size"
  let reads : List (Act cx) := [.read p "r" []]
  let base := (st.applyAll reads).measureOf size p "len"
  let cuts : List (List (Act cx)) := ["i0", size].map fun hi =>
    let x := j ++ hi
    [Act.formRange x (x ++ "len") "xs" [] refTy (slice "i0" hi (some p)) (n hi),
     .write "r" [] (.value x) (x ++ "ver")]
  let arms := cuts.map base.applyAll
  (join cx j base arms, st.actsFormed reads && base.WellFormed && cuts.all base.actsFormed && joinFormed j base arms)

def a1 := layer ReboundRange.seed "A"
def a2 := layer a1.1 "B"
def a3 := layer a2.1 "C"
def st := a3.1.applyAll [.read "parent" "r" [],
  SlicePositions.cut "last" (slice "i0" "i0" (some "parent")) 0]
def seen := (st.locationsIn (fun _ => true) (fun _ _ => none) (st.nodes.length + 1) "last" []).2

#guard a1.2 && a2.2 && a3.2 && st.WellFormed
-- The two upper bounds differ, but both arms give one shape. Each join
-- contributes exactly one more range step, and each shared parent is read
-- once.
#guard noRepeat (seen.map (·.1)) && seen.map (·.2.length) == seen.map fun _ => 1
#guard ["A r", "B r", "C r", "last"].zipIdx.all fun (x, i) =>
  st.allLocations x == [SlicePositions.runs (i + 2)]

end SharedParents

/-! ## Page and segment indices supplied on a back edge -/
namespace TerminalIndex

open EqualExtents

def cells (pages : Bool) : TypeCells T :=
  { arrayCells with
    pageSize := fun _ => if pages then 2 else 0
    segmented := fun _ => !pages
    segmentExtent := fun _ _ i => if i < 2 then some (i, i + 1) else none }
def env (pages : Bool) : StateSetting := { cx with rangeCells := some (cells pages) }
def selector (pages : Bool) (index : String) : Capture :=
  if pages then .page index else .segment index
def full : Owned := arrV [3, 7, 8, 9]
def changes (pages : Bool) : Bool × Bool :=
  let σ := env pages
  let data := if pages then full else storage 7
  let count := if pages then 2 else 1
  let sel := selector pages "i0"
  let seed := ({} : State σ).applyAll
    [.lit "data" data T.wordStorage, .declare "xs" "xs" "data" "xs0",
     .lit "i0" (u 0) u64, .lit "one" (u 1) u64,
     .formRange "orig" "n" "xs" [] refTy sel (lit count), .declare "r" "r" "orig" "binding"]
  let h : HeaderInfo :=
    { name := "H", writes := [("r", { path := [] })], summaries := [("r", [runOf "xs" (if pages then .page else .segment)])] }
  let hdr := header σ (fun _ _ => false) seed h
  let next := selector pages "k"
  let computeIndex : Act σ := .row "k" "+" ["i0", "one"] u64
  let body : List (Act σ) := [computeIndex, .formRange "new" "n1" "xs" [] refTy next (lit count),
    .write "r" [] (.value "new") "next"]
  let back := hdr.applyAll body
  let orig := RangeChoice.cap "xs" (if pages then [0, 1] else [0])
  let now := RangeChoice.cap "xs" (if pages then [2, 3] else [1])
  let a : ArrivalAt σ :=
    { entry := machine.entry, history := [rootOf "r"], took := machine.took,
      place := machine.place, store := storeOf [("xs", .owned data), ("r", orig)] }
  let b := { a with store := storeOf [("xs", .owned data), ("r", now)] }
  let v := val machine [] [("orig", orig), ("n", o count)]
  let first := h.withSummaries seed a v
  let w := first.supply [("new", some now), ("n1", some (o count))]
  let later := h.withSummaries back b w
  let input := !seed.has "k" && h.formedIn seed [back] && hdr.actsFormed body && back.WellFormed &&
    summaryAgreement σ seed h first a &&
    rangeAt σ (hdr.perform computeIndex) w a "new" "xs" [] refTy next (lit count) &&
    (checkCovers σ back b w (fun _ => "")).problems.isEmpty
  (input, summaryAgreement σ seed h later b && (checkCovers σ hdr b later (fun _ => "")).problems.isEmpty)

#guard (changes true).1 && (changes false).1
#guard (changes true).2
#guard (changes false).2

end TerminalIndex

/-! ## REF-4. Adding to a partial page keeps its captured extent -/
namespace CapturedPage

open EqualExtents

def env : StateSetting := (TerminalIndex.env true).withOwnership
def oneSlot : Owned := .agg false 0 (Parts.ofList [some (u 1), some (u 2), some (u 0),
  some (.agg false 0 (Parts.ofList [some (u 3), none]))])
def filled : Option Owned := do
  let el := Ty.int 64 false
  let result ← winPlaceBack.eval Layouts.machine [Ty.prelude "Paged" [el], el] [oneSlot, u 7]
  result.windows.head?
def operandsAtPage := ({} : State env).applyAll
  [.lit "data" oneSlot T.wordStorage, .declare "xs" "xs" "data" "xs0", .lit "i0" (u 0) u64]
def seed := operandsAtPage.applyAll
  [.formRange "page" "n" "xs" [] refTy (.page "i0") (lit 1), .declare "r" "r" "page" "binding"]
def h : HeaderInfo :=
  { name := "H", writes := [("xs", { path := [] })], summaries := [("r", [runOf "xs" .page])] }
def hdr := header env (fun _ _ => false) seed h
def saved := RangeChoice.cap "xs" [0]
def original := storeOf [("xs", .owned oneSlot), ("r", saved)]
def start : ArrivalAt env :=
  { entry := original, store := original, took := machine.took, place := machine.place,
    history := #[⟨[], .refBind (rootOf "r") [slot 0] ⟨some (pl "xs").run, []⟩, [], false⟩] }
def write (p : Place) : Event := ⟨[], .access { kind := .write, place := p }, [], false⟩
def visit (cap : Held) : ArrivalAt env :=
  { start with
    store := storeOf [("xs", .owned (filled.getD oneSlot)), ("r", cap)]
    history := (start.history.push (write (slot 1))).push (write ((pl "xs").below [Layout.len])) }
def v := val machine [] [("page", saved), ("n", o 1)]
def first := h.atArrival seed seed start v (fun _ => none)
def advanced := first.supply [("H xs", filled.map Held.owned)]
def later (cap : Held) := h.atArrival seed hdr (visit cap) advanced (fun _ => none)

#guard filled == some (storage 7) && !WinOp.placeBack.invalidation [pl "xs"] (slot 0)
#guard seed.WellFormed && h.formedIn seed [hdr] && summaryAgreement env seed h first start &&
  rangeAt env operandsAtPage v start "page" "xs" [] refTy (.page "i0") (lit 1)
#guard (checkCovers env hdr (visit saved) advanced (fun _ => "")).problems.isEmpty &&
  env.refValid (visit saved).history (rootOf "r") &&
  sameHeld (selectionAt (TerminalIndex.cells true) (visit saved).store (pl "xs") T.wordStorage
    (contentIn (evalAll env first hdr)) (.page "i0")) (some (RangeChoice.cap "xs" [0, 1]))
#guard summaryAgreement env seed h (later saved) (visit saved) &&
  (checkCovers env hdr (visit saved) (later saved) (fun _ => "")).problems.isEmpty
#guard
  let grown := RangeChoice.cap "xs" [0, 1]
  !summaryAgreement env seed h (later grown) (visit grown)
#guard
  let (st, m) := hdr.valuesFor ["r"]
  let memo := evalAll env (later saved) st
  sameHeld ((m.length "r").bind (contentIn memo)) (some (o 1)) &&
    sameHeld ((m.deref "r").bind (contentIn memo)) (some (.owned (projV [3])))

end CapturedPage

/-! ## A join between two live header choices -/
namespace JoinedHolders

def seed := ({} : Cx).applyAll
  [.lit "three" (u 3) u64, .lit "seven" (u 7) u64, .lit "zero" (u 0) u64,
   .declare "x" "x" "three" "x0", .declare "y" "y" "seven" "y0",
   .form "rx" "x" [] (T.ref u64) none, .form "ry" "y" [] (T.ref u64) none,
   .declare "p" "p" "rx" "p0", .declare "q" "q" "ry" "q0", .declare "r" "r" "rx" "r0"]
def h : HeaderInfo :=
  { name := "H", writes := [("p", { path := [] }), ("q", { path := [] })],
    summaries := [("p", [{ root := "x", steps := [] }]), ("q", [{ root := "y", steps := [] }])] }
def hdr := header cx never seed h
def bind (key : String) : Act cx := .write "r" [] (.value (h.summaryName key)) ("via " ++ key)
def arms := [hdr.perform (bind "p"), hdr.perform (bind "q")]
def joined := join cx "J" hdr arms
def store (root : String) := storeOf
  [("x", o 3), ("y", o 7), ("p", .ref (pl "x")), ("q", .ref (pl "y")), ("r", .ref (pl root))]
def a : ArrivalAt cx :=
  { arriveCx [] with entry := store "x", store := store "x", history := ["p", "q", "r"].map rootOf }
def v := h.withSummaries seed a (val a [])
def visit (i : Nat) : ArrivalAt cx :=
  { a with store := store (if i == 0 then "x" else "y"), took := fun j => if j == "J" then some i else none }
def choice (i : Nat) : SValuation := { v with took := (visit i).took }
def clause (r : String) := Stated.rel (.cmp .le (lit 0) (deref r))
def mapped := joined.valuesFor ["r"] (requests := some (clause "r").readUses)
def supplied (i : Nat) := (choice i).supply (mapped.2.batch cx (pointFrame cx joined (choice i) (visit i)))
def withRef := joined.perform (.read "viaR" "r" [])
def update : Act cx := .through "viaR" [] (.value "zero") "put"

#guard h.formedIn seed [] && summaryHolds seed h v a && covers hdr a v &&
  (bind "p").formedIn hdr && (bind "q").formedIn hdr && joinFormed "J" hdr arms && joined.WellFormed
#guard [0, 1].all fun i =>
  let w := supplied i
  let f := pointFrame cx joined w (visit i)
  let es := (joined.targetsOf joined.nodes.length "J r").filter (RefTarget.selected w (evalAll cx w joined))
  covers joined (visit i) w && joined.bindingsApart ["r"] && joined.readsTarget "J r" &&
    es.map (·.root) == [if i == 0 then "x" else "y"] &&
    es.all (fun t => targetAt cx joined w (visit i).store t (.ref (pl t.root)) u64) &&
    frameReads cx f [deref "r"] && mapped.2.inputs.isEmpty
def reads (i : Nat) : Bool :=
  let (st, m) := mapped
  let memo := evalAll cx (supplied i) st
  (m.deref "r").any fun key => sameHeld (contentIn memo key) (some (o (if i == 0 then 3 else 7)))
#guard reads 0
#guard reads 1
-- A live choice on the other arm cannot authorize this arm's observation.
#guard
  let w := (supplied 0).supply ((hdr.targetsOf hdr.nodes.length "H p").filterMap fun t =>
    t.choice.map fun key => (key, none))
  (SameAddress.chosen joined "J r" w).isEmpty &&
    ((mapped.2.deref "r").bind (contentIn (evalAll cx w mapped.1))).isNone
#guard update.formedIn withRef && [0, 1].all fun i =>
  let st := withRef.perform update
  let get := fun x => (st.rootVer x).bind (contentIn (evalAll cx (choice i) st))
  sameHeld (get "x") (some (o (if i == 0 then 0 else 3))) &&
    sameHeld (get "y") (some (o (if i == 0 then 7 else 0)))

end JoinedHolders

/-! ## A join of a header's reference and one an arm forms

One arm keeps the reference the header gives `p`, which a choice of the
header selects, and the other binds `r` to a reference to `y` formed before
the loop, which only the join's condition selects. The reference parameter
of `look` has its value on either arm, so the call's clause is a fact after
it. -/
namespace KeptOrFormed

open ReturnReads (look)
open JoinedHolders (hdr bind choice visit store)

def bothArms := [hdr.perform (bind "p"), hdr.perform (.write "r" [] (.value "ry") "formed")]
def before : Cx := (join cx "J" hdr bothArms).perform (.read "viaR" "r" [])
def small : Stated := .rel (.cmp .le (deref "q") (lit 7))
def info : CallInfo cx := look "viaR" u64 [{ route := none, body := small }]
def after : Cx := callContinuation cx before info
def returned (i : Nat) : RelFrame cx.toRelSetting :=
  returnFrame cx [{ entryOf "q" (T.ref u64) (.ref (pl (if i == 0 then "x" else "y"))) with root := rootOf "r" }]
    (entryOf "out" u64 (o 0)) (visit i).store (visit i).store (visit i).history
def reads : ReadMap := (callReadMap cx before info).2
def answered (i : Nat) : SValuation :=
  ((choice i).supply [("answer", some (o 0))]).supply (reads.batch cx (returned i))

#guard joinFormed "J" hdr bothArms && before.WellFormed && info.formedIn before
#guard (before.targetsOf before.nodes.length "viaR").map (fun t => (t.root, t.choice.isSome, t.cond.isEmpty)) ==
  [("x", true, false), ("y", false, false)]
#guard after.facts.any (·.id == "look postcondition 0")
#guard [0, 1].all fun i => covers before (visit i) (choice i) && covers after (visit i) (answered i) &&
  (reads.deref "q").any fun key =>
    sameHeld (contentIn (evalAll cx (answered i) after) key) (some (o (if i == 0 then 3 else 7)))
-- The fact is of the value read: with 8 there it does not hold.
#guard [0, 1].all fun i => (reads.batch cx (returned i)).all fun (key, _) =>
  !covers after (visit i) ((answered i).supply [(key, some (o 8))])

end KeptOrFormed

/-! ## A local invariant immediately following a header

An arbitrary covering valuation need not realize the incoming edge.
The point frame still reads p, even when its symbolic choice is missing. -/
namespace LocalAfterHeader

open JoinedHolders

def inv : LocalInvariant := { name := "nonnegative", rel := .cmp .le (lit 0) (deref "p"), certificate := none }
def erased := v.supply ((hdr.targetsOf hdr.nodes.length "H p").filterMap fun t =>
  t.choice.map fun key => (key, none))
def selected (w : SValuation) := SameAddress.chosen hdr "H p" w
def physical (w : SValuation) :=
  let f := pointFrame cx hdr w a
  covers hdr a w && frameReads cx f (hdr.readsFor [.rel inv.rel]) &&
    evalInt cx.toRelSetting f (deref "p") == some 3
def observation (w : SValuation) :=
  let (st, m) := hdr.valuesFor ["p"] (requests := some (clause "p").readUses)
  (m.deref "p").bind (contentIn (evalAll cx w st))

#guard hdr.bindingsApart (Stated.rel inv.rel).names && hdr.readsTarget "H p" &&
  (clause "p").readUses.any (fun u => u.root == "p" && u.selection == some false)
#guard physical v && summaryHolds seed h v a && selected v == ["x"] && sameHeld (observation v) (some (o 3))
#guard physical erased && !summaryHolds seed h erased a && (selected erased).isEmpty && (observation erased).isNone

-- The unrestricted premise would demand a singleton even in the last case.
example (st : Cx) (here : ArrivalAt cx) (w : SValuation) (ver : String) (occ : ReadUse)
    (hc : CoversUnder cx st here w) (hu : occ ∈ (Stated.rel inv.rel).readUses)
    (hs : occ.selection = some false) (hn : st.names.lookup occ.root = some "p")
    (hr : st.rootVer "p" = some ver) (ht : st.readsTarget ver = true)
    (empty : SameAddress.chosen st ver w = []) :
    ¬ ReadsAvailable cx st here [.rel inv.rel] := by
  intro available
  obtain ⟨_, _, _, _, t, one, _⟩ :=
    (available.2 w trivial hc occ (by simp [hu])).2.2 false hs "p" ver hn hr ht
  unfold SameAddress.chosen at empty
  rw [one] at empty
  contradiction

-- The composition step can use exactly the witness of the preceding
-- acts. It must return that same predecessor in the FromInput chain.
example (piece : LocalInvariantHolds) (σ : StateSetting) (st : State σ) (here : ArrivalAt σ)
    (deriveAt : State σ → Obligation → Bool) (out : SValuation → Prop) (w : SValuation)
    (laws : StateLaws σ) (sound : DerivesSound σ deriveAt) (formed : st.WellFormed = true)
    (apart : st.bindingsApart (Stated.rel inv.rel).names = true)
    (reads : ReadsAvailable σ st here [.rel inv.rel] out)
    (held : ReadsHeld σ st here (st.readsFor [.rel inv.rel])) (folds : StoresFold here) (realized : out w)
    (covered : CoversUnder σ st here w) :
    ∃ u, CoversUnder σ (st.localInvariant deriveAt inv "local") here u ∧ FromInput st here out u := by
  obtain ⟨u, hu, kept⟩ := piece σ deriveAt st inv "local" here out laws sound formed apart reads held folds w realized covered
  exact ⟨u, hu, w, realized, covered, kept⟩

end LocalAfterHeader

/-! ## STATE-5. An inner invariant reads an outer header's reference -/
namespace InnerInvariant

open JoinedHolders LocalAfterHeader

def inner : HeaderInfo :=
  { name := "I", writes := [], invariants := [.rel "nonnegative" inv.rel] }
def before := headerValues cx never hdr inner
def allowed (w : SValuation) :=
  summaryHolds hdr inner w a && covers before a w && frameReads cx (pointFrame cx before w a)
    (before.readsFor inner.stated)

#guard inner.formedIn hdr [before] && allowed v && selected v == ["x"] &&
  sameHeld (observation v) (some (o 3))
#guard allowed erased && physical erased && (selected erased).isEmpty && (observation erased).isNone

-- With no inner summaries, summary agreement alone admits every
-- valuation, including one that lost the outer choice.
example (st : Cx) (here : ArrivalAt cx) (w : SValuation) (ver : String) (occ : ReadUse)
    (hc : CoversUnder cx st here w) (hu : occ ∈ inner.stated.flatMap Stated.readUses)
    (hs : occ.selection = some false) (hn : st.names.lookup occ.root = some "p")
    (hr : st.rootVer "p" = some ver) (ht : st.readsTarget ver = true)
    (empty : SameAddress.chosen st ver w = []) :
    ¬ ReadsAvailable cx st here inner.stated (fun u => SummaryHolds cx st inner u here) := by
  intro available
  obtain ⟨_, _, _, _, t, one, _⟩ := (available.2 w rfl hc occ hu).2.2 false hs "p" ver hn hr ht
  unfold SameAddress.chosen at empty
  rw [one] at empty
  contradiction

-- The predecessor condition preserves the outer choice even for
-- an inner loop with no summaries of its own.
example (st input : Cx) (here : ArrivalAt cx) (out : SValuation → Prop)
    (n : SNode cx) (mem : n ∈ st.nodes) (w : SValuation)
    (present : ∀ v, out v → CoversUnder cx input here v →
      (contentIn (evalAll cx v st) n.name).isSome = true)
    (missing : contentIn (evalAll cx w st) n.name = none) :
    ¬ FromHeader st input inner here out w := by
  rintro ⟨v, reached, covered, kept, _⟩
  have ok := present v reached covered
  rw [kept n mem, missing] at ok
  contradiction

-- Use the edge's witness both for the inner batch and for the
-- constraint passed to the next point. The input may be a back edge.
example (piece : HeaderCoversEveryIteration) (σ : StateSetting) (derives : State σ → Obligation → Bool)
    (entering input : State σ) (loop : HeaderInfo) (nexts : List (State σ))
    (here : ArrivalAt σ) (out : SValuation → Prop) (v : SValuation)
    (sound : DerivesSound σ derives) (laws : StateLaws σ)
    (wf : entering.WellFormed = true) (wn : ∀ s ∈ nexts, s.WellFormed = true)
    (valid : loop.formedIn entering nexts = true)
    (apart : (headerValues σ derives entering loop).bindingsApart
      (loop.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derives loop entering nexts = none)
    (arrived : HeaderArrival σ entering loop nexts input here v)
    (reached : out v) (covered : CoversUnder σ input here v)
    (reads : ReadsAvailable σ (headerValues σ derives entering loop) here loop.stated
      (FromHeader entering input loop here out)) :
    ∃ w, CoversUnder σ (header σ derives entering loop) here w ∧ FromHeader entering input loop here out w := by
  obtain ⟨w, hw, kept, selected, owns, _⟩ := piece σ derives entering loop nexts here sound laws
    wf wn valid apart accepted input v out reached arrived reads
  exact ⟨w, hw, v, reached, covered, kept, selected, owns⟩

end InnerInvariant

/-! ## Placing a declaration must preserve the old node contents -/
namespace PlacementDependency

def values := (({} : Cx).addNode "old" (.ver .base) u64).perform (.lit "seven" (u 7) u64)
def st := values.addValue "ptr" (.ref [{ cond := [], root := "r", ver := "old", path := [] }]) (T.ref u64)
def bindRoot (root : String) : Act cx := .declare root root "seven" "new"
def before : ArrivalAt cx := { arriveCx [] with place := fun _ => none }
def after : ArrivalAt cx :=
  { before with
    store := storeOf [("r", o 7)]
    place := fun x => if x == "r" then some (pl "r") else none }
def v (a : ArrivalAt cx) := val a [("old", u 7)]

#guard st.WellFormed && covers st before (v before) && (bindRoot "s").formedIn st
#guard (contentIn (evalAll cx (v before) st) "ptr").isNone
#guard sameHeld (contentIn (evalAll cx (v after) st) "ptr") (some (.ref (pl "r")))
#guard covers (st.perform (bindRoot "r")) after (v after)
#guard !(bindRoot "r").formedIn st
#guard (bindRoot "r").formedIn values

-- Placing r would also activate the entry check for an unrelated old version.
def withEntry := values.addNode (entryVerName "r") (.ver (.value "seven")) u64
#guard withEntry.WellFormed && covers withEntry before (v before)
#guard !covers (withEntry.perform (bindRoot "r")) after (v after)
#guard !(bindRoot "r").formedIn withEntry && (bindRoot "s").formedIn withEntry

def rangeNodes (root : String) : List Cx :=
  let src : RangeSource := ⟨root, "cap", none, []⟩
  let s := values.addValue "cap" .own EqualExtents.refTy
  [s.addValue "item" (.slot "old" src [.index "seven"]) u64,
   s.addValue "items" (.projection "old" src) (T.projection u64),
   s.addNode "store" (.ver (.slots "old" src [] .effect)) u64,
   s.addNode "effect" (.ver (.region "old" "old" src { path := [] })) u64]
#guard (rangeNodes "s").all fun t => t.WellFormed && (bindRoot "r").formedIn t
#guard (rangeNodes "r").all fun t => t.WellFormed && !(bindRoot "r").formedIn t

end PlacementDependency

/-! ## A constant first read on another input of a join -/
namespace JoinedConstant

open ConstantRoot

def joined := join cx "J" st [st', st]
def chosen (i : Nat) : ArrivalAt cx := { aN with took := fun x => if x == "J" then some i else none }
def later := joined.perform again

#guard joinFormed "J" st [st', st] && joined.WellFormed && again.formedIn joined
#guard joined.isVer "K N" && (joined.rootVer (State.constRootName "N")).isNone
#guard covers joined (chosen 1) (val (chosen 1) []) && !covers later (chosen 1) (val (chosen 1) [])
#guard covers later (chosen 0) ((val aN [("K N", u 8)]).atJoin st' aN "J" 0)
#guard ((other.atJoin st aN "J" 1).base "K N").any (·.same (u 8))
#guard covers later (chosen 1) ((val aN []).atJoin st aN "J" 1)
#guard covers later (chosen 1) (other.atJoin st aN "J" 1)
#guard ((other.atJoin st' aN "J" 0).base "K N").any (·.same (u 7))

end JoinedConstant

/-! ## Measuring a referent outside its protected paths -/
namespace IndependentExtent

def st := entryRoots cx (sigOf [("p", EqualExtents.refTy, true)])
def a : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "xs")), ("xs", .owned (arrV [3]))] [] [("p^", "xs")] with
    history := [rootOf "p"] }
def later : ArrivalAt cx :=
  { a with store := storeOf [("p", .ref (pl "xs")), ("xs", .owned (arrV [3, 7]))] }
def v (xs : List Int) := val later [("entry p^", arrV [3])] [("target ref", .owned (arrV xs))]
def form : Act cx := .form "ref" "p^" [] EqualExtents.refTy (some (lit 2))
def formed := st.perform form

#guard form.formedIn st && !st.versionRead "p^" [] && covers st later (v [3, 7])
#guard extentAt cx st (v [3, 7]) later "p^" [] EqualExtents.refTy (some (lit 2))
#guard !extentAt cx st (v [3, 7]) later "p^" [] EqualExtents.refTy (some (lit 1))
#guard independentRead cx st (v [3, 7]) later "target ref" "p^" []
#guard !independentRead cx st (v [3]) later "target ref" "p^" []
#guard formed.WellFormed && formed.facts.any (·.id == "ref:formation")
#guard sameHeld (contentIn (evalAll cx (v [3, 7]) formed) "length ref") (some (o 2))
#guard covers formed later (v [3, 7])
#guard factBad formed later (v [3])

end IndependentExtent

/-! ## STATE-2. The selected type determines the length

The array [1,7] has length two. The other type in this fixture
uses the first slot as its length word, giving one. Exercise both
ways a whole read can return an older name. -/
namespace ReusedExtent

def layout : StateSetting :=
  { cx with
    toRelSetting := { setting with
      measure := fun t m w =>
        if setting.sameTy t T.wordStorage && m == "len" then
          (w.at? [Layout.slots]).bind IndexSupport.lengthWord
        else tMeasure t m w }
    measurePath := fun t w m =>
      if setting.sameTy t T.wordStorage && m == "len" then some [Layout.slots, 0]
      else tMeasurePath t w m }
def xs := arrV [1, 7]
def here : ArrivalAt layout :=
  let s := storeOf [("xs", .owned xs)]
  { store := s, entry := s, history := [], took := fun _ => none, place := fun r => some (pl r) }
def inputs : SValuation :=
  { base := fun x => if x == "V" then some xs else none,
    own := fun x => if x == "old" then some (.owned xs) else none,
    place := here.place, took := here.took }
def input (whole : Bool) (ty : T) : State layout :=
  let empty : State layout := {}
  let st := if whole then
      (empty.addValue "old" .own ty).addNode "V" (.ver (.value "old")) (T.arr u64)
    else
      (empty.addNode "V" (.ver .base) (T.arr u64)).addValue "old" (.read "V" []) ty
  st.setRoot "xs" "V"
def act : Act layout := .form "ref" "xs" [] EqualExtents.refTy (some (lit 2))
def taken (st : State layout) : Bool :=
  let out := st.perform act
  let memo := evalAll layout inputs out
  st.WellFormed && act.formedIn st && (checkCovers layout st here inputs (fun _ => "")).problems.isEmpty &&
    formalValid st here "xs" && st.versionRead "xs" [] &&
    extentAt layout st inputs here "xs" [] EqualExtents.refTy (some (lit 2)) &&
    out.nodes.all fun n => st.has n.name || (contentIn memo n.name).any fun h => typedHeld layout h n.ty
def correct (st : State layout) : Bool :=
  let out := st.perform act
  out.facts.any (·.id == "ref:formation") &&
    sameHeld (contentIn (evalAll layout inputs out) "length ref") (some (o 2)) &&
    (checkCovers layout out here inputs (fun _ => "")).problems.isEmpty
def falseEquation (whole : Bool) : Bool :=
  let st := input whole T.wordStorage
  let out := st.perform act
  taken st && out.canon "target ref" == "old" &&
    sameHeld (contentIn (evalAll layout inputs out) "length ref") (some (o 1)) &&
    (checkCovers layout out here inputs (fun _ => "")).problems.any
      (·.startsWith "the fact ref:formation ")

#guard layout.typed xs (T.arr u64) && layout.typed xs T.wordStorage &&
  layout.measure (T.arr u64) "len" xs == some 2 && layout.measure T.wordStorage "len" xs == some 1
#guard [false, true].all fun whole =>
  let st := input whole (T.arr u64)
  taken st && correct st && (st.perform act).canon "target ref" == "old"
#guard !falseEquation false
#guard !falseEquation true
#guard [false, true].all fun whole =>
  let st := input whole T.wordStorage
  !st.nodeKinds && !st.WellFormed && correct st
#guard !(Act.write "xs" [] (.value "old") "new" : Act layout).formedIn (input false T.wordStorage)

-- A canonical key can already be occupied when valuesFor requests it.
def reserved : State layout :=
  let st := ({} : State layout).addNode "V" (.ver .base) (T.arr u64)
  let st := st.addValue (versionReadName "V" []) (.read "V" []) T.wordStorage
  { st with roots := [("xs", "V")], names := [("xs", "xs")] }
#guard !reserved.WellFormed || correct reserved
#guard !reserved.WellFormed ||
  let (st, m) := reserved.valuesFor ["xs"]
  ((m.name "xs").bind st.tyOf).any (layout.sameTy (T.arr u64))

def nested (ty : T) : State layout :=
  let st := ({} : State layout).addNode "rows" (.ver .base) (T.arr (T.arr u64))
  (st.addValue "i" (.lit (u 0)) u64).addValue "prior" (.read "rows" [.index "i"]) ty
def readsAsArray (st : State layout) :=
  let out := st.readVer "next" "rows" [.index "i"]
  (out.tyOf (out.canon "next")).any (layout.sameTy (T.arr u64))
#guard (nested (T.arr u64)).WellFormed && readsAsArray (nested (T.arr u64))
#guard !(nested T.wordStorage).WellFormed || readsAsArray (nested T.wordStorage)

-- TransfersExtend also covers arbitrary well-formed input graphs.
-- An unchecked reference descriptor must not create a mistyped reusable
-- entry read when mapLeg takes the formal's private snapshot.
def mapped (ty : T) : Cx :=
  let t : RefTarget := { root := "p^", ver := entryVerName "p^", path := [], cond := [] }
  let st := IndependentExtent.st.addValue "alt" (.ref [t]) (T.ref ty)
  st.declare "holder" "holder" "alt" "hv"
def mappedEntry (ty : T) :=
  let st := mapped ty
  st.valuesFor ["holder"] st.rootVer
#guard (mapped T.wordStorage).WellFormed && (mapped (T.arr u64)).WellFormed
#guard
  let (st, m) := mappedEntry (T.arr u64)
  st.WellFormed && (m.entryDeref "holder").any fun x =>
    (st.tyOf x).any (cx.sameTy (T.arr u64))
#guard (mappedEntry T.wordStorage).1.WellFormed

end ReusedExtent

/-! ## REF-2. A parent capture has to remain valid when sliced -/
namespace ParentValidity

open EqualExtents

def accepted (st : Cx) (a : ArrivalAt cx) :=
  rangeAt cx st (subVal 1) a "s" "xs" [] refTy subslice (lit 1)
def bound := parentState.perform (.declare "p" "binding" "r" "pv")
def atBinding (slots : List Place) : ArrivalAt cx :=
  { machine with
    history := [rootOf "binding"]
    store := storeOf [("xs", .owned (storage 7)), ("binding", .range (pl "xs").run slots)] }
def current := atBinding [slot 0, slot 1]

#guard !accepted parentState machine
#guard !accepted parentState { machine with history := [] }
#guard covers bound current (subVal 1)
#guard referenceValid bound current (subVal 1) "r"
#guard accepted bound current
#guard !accepted bound { current with history := [rootOf "r"] }
#guard !accepted bound (atBinding [slot 1, slot 0])

end ParentValidity

/-! ## REF-2, REF-4. A live temporary root can name another capture

The memo keeps the first slot. After that binding ends, the same root
can again have valid history, this time for the second slot. -/
namespace TemporaryCapture

open EqualExtents

def traced : StateSetting := cx.withOwnership
def parent : State traced := ({} : State traced).applyAll
  [.lit "data" (storage 7) T.wordStorage, .declare "xs" "xs" "data" "xs0",
   .lit "i0" (u 0) u64, .lit "i1" (u 1) u64,
   .formRange "r" "size" "xs" [] refTy left (lit 1)]
def cut := slice "i0" "i1" (some "r")
def inputs := (witnessFor [slot 0] 1).supply
  [("s", some (.range (pl "xs").run [slot 0])), ("length", some (o 1))]
def bind (b : Place) (es : List Place) : Event :=
  ⟨[], .refBind (rootOf "r") es ⟨some b.run, []⟩, [], false⟩
def firstBind := bind (pl "xs") [slot 0]
def ended : History := #[firstBind, ⟨[], .scopeEnd [rootOf "r"], [], false⟩]
def visit (h : History) : ArrivalAt traced :=
  { store := machine.store, entry := machine.entry, history := h, place := machine.place, took := machine.took }
def accepts (h : History) :=
  rangeAt traced parent inputs (visit h) "s" "xs" [] refTy cut (lit 1)
def rebound := ended.push (bind (pl "xs") [slot 1])

#guard parent.WellFormed && (Act.formRange "s" "length" "xs" [] refTy cut (lit 1)).formedIn parent
#guard (visit rebound).store.get? (pl "r") == none && traced.refValid rebound (rootOf "r")
#guard sameHeld (contentIn (evalAll traced inputs parent) "r") (some (.range (pl "xs").run [slot 0]))
#guard accepts #[firstBind] && !accepts ended
#guard !accepts rebound
#guard !accepts (ended.push (bind (pl "other") [slot 0]))
#guard !accepts #[] && accepts (ended.push firstBind)
#guard !accepts #[⟨[], .refBind (rootOf "r") [slot 0] ⟨none, []⟩, [], false⟩]

def ordered (es : List Place) (i : Nat := 1) :=
  let st := ({} : State traced).applyAll
    [.lit "data" (storage 7) T.wordStorage, .declare "xs" "xs" "data" "xs0",
     .lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "i2" (u 2) u64,
     .formRange "r" "size" "xs" [] refTy whole (lit 2)]
  rangeAt traced (st.alias "parent" "r") (subVal i) (visit #[bind (pl "xs") es])
    "s" "xs" [] refTy (slice "i1" "i2" (some "parent")) (lit 1)
#guard ordered [slot 0, slot 1]
#guard !ordered [slot 0, slot 1] 0
#guard !ordered [slot 1, slot 0]

end TemporaryCapture

/-! ## EFF-1. The suffix of a window selector starts at its element -/
namespace SelectorSuffix

def lastHi : RowRegion := { path := [], selection := .window "last", suffix := [.field "hi"] }
def env (row : RowRegion) : StateSetting :=
  { cx with
    rowWrites := fun _ => [("p", row)]
    rowSlots := fun _ _ sel _ => if sel == .window "last" then some [1] else none }
def refTy := T.ref (T.arr T.pair)
def caller (row : RowRegion) : State (env row) := ({} : State (env row)).applyAll
  [.lit "pairs" OverlappingActuals.pairArray (T.arr T.pair), .declare "xs" "xs" "pairs" "xs0",
   .form "ptr" "xs" [] refTy none, .lit "one" (u 1) u64]
def info (row : RowRegion) : CallInfo (env row) :=
  { callee := "update", values := [("k", "one")], refs := [("p", "ptr")],
    ctx := { params := [("p", refTy), ("k", u64)] },
    contract := { params := ["p", "k"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def accepted (row : RowRegion) := (info row).formedIn (caller row)

#guard
  let a := arriveCx [("xs", .owned OverlappingActuals.pairArray)]
  let t : RefTarget := { root := "xs", ver := "xs0", cond := [], path := [] }
  rowPlaces (env lastHi) (caller lastHi) (val a []) a.store "ptr" t lastHi ==
    some [(pl "xs").below [Layout.slots, 1, 1]]
#guard accepted lastHi
#guard accepted { lastHi with suffix := [] }
#guard !accepted { lastHi with selection := .whole }
#guard !accepted { lastHi with suffix := [.field "missing"] }
#guard !accepted { path := [], selection := .measure "missing" }
#guard accepted { path := [.index "k", .field "hi"] }
#guard !accepted { path := [.index "k", .field "hi"], selection := .window "last" }

end SelectorSuffix

/-! ## WIN-2. The slots a row names past a subscript's bound

A subscript selects a slot below `len`, as `StateLaws.slot_outside` states. A
row's window part `next` is the slot at `len`, and a run of segments holds
more elements than its `len`, which counts its segments. The setting `env`
meets that law on both contents. While `RowRegion.places` resolved a row's
positions by the subscript's map, a write of `next` named no slot, a write of
the second of two segments of two elements named none, and one of `all` named
the first two of the four elements. The setting's `rowSlots` now names the
slots themselves, the start of a circular buffer applied. -/
namespace RowStorage

def slotsOf : T → Owned → SRowSelection → (String → Option Int) → Option (List Nat) := fun _ w sel idx =>
  match sel with
  | .window "next" => match w.at? [Layout.len], w.at? [Layout.cap], w.at? [Layout.head] with
    | some (.int _ _ n), some (.int _ _ c), some (.int _ _ h) => some [(h.toNat + n.toNat) % c.toNat]
    | _, _, _ => none
  | .segment i => (idx i).map fun z => [2 * z.toNat, 2 * z.toNat + 1]
  | .all => match w.at? [Layout.cap] with
    | some (.int _ _ n) => some (List.range n.toNat)
    | _ => none
  | _ => none
def env : StateSetting :=
  { cx with
    rowSlots := slotsOf
    layoutSupport := fun _ _ q => match q with
      | .rowSlots _ | .segment _ => [[Layout.cap], [Layout.head]]
      | _ => [] }
/-- One filled slot of two. -/
def window : Owned := .agg false 0 (Parts.ofList
  [some (u 1), some (u 2), some (u 0), some (.agg false 0 (Parts.ofList [some (u 5), none]))])
/-- One filled slot of two, whose elements start at the second. -/
def ring : Owned := .agg false 0 (Parts.ofList
  [some (u 1), some (u 2), some (u 1), some (.agg false 0 (Parts.ofList [none, some (u 5)]))])
/-- Two segments of two elements each. -/
def segments : Owned := .agg false 0 (Parts.ofList [some (u 2), some (u 4), some (u 0), some (projV [1, 2, 3, 4])])
def places (σ : StateSetting) (w : Owned) (ty : σ.Ty) (sel : SRowSelection) : Option (List Place) :=
  RowRegion.places σ { path := [], selection := sel } (fun x => if x == "k" then some 1 else none) ty
    (.ref (pl "xs")) (some w)
def at' (i : Nat) : Place := (pl "xs").below [Layout.slots, i]

#guard [(window, (1 : Int)), (segments, 2)].all fun (w, n) =>
  env.measure T.wordStorage "len" w == some n &&
    [-1, 0, 1, 2, 3, 4].all fun z => (env.slot T.wordStorage w z).isSome == decide (0 ≤ z ∧ z < n)
#guard places env window T.wordStorage (.window "next") == some [at' 1]
#guard places env ring T.wordStorage (.window "next") == some [at' 0]
#guard places env segments T.wordStorage (.segment "k") == some [at' 2, at' 3]
#guard places env segments T.wordStorage .all == some [at' 0, at' 1, at' 2, at' 3]

end RowStorage

/-! ## EdgeActsCovered: an atomic statement's state placed over another root

`ActTaken`'s `.atomic` case, main's with the corrected model's conjuncts,
leaves the store unchanged under every store root but the object's, and
nothing kept the state's other roots off that store root. The ordinary root
`c` holds 9 at its binding. The atomic statement's root `s` is placed at the
same place, and the store there now holds 7, which another strand wrote.
Every conjunct the case states holds:
- `s` is placed, and the store there holds its new version's content;
- the entry, the choices and the other roots' places are `arriveCx`'s;
- the store has no root but `c`'s binding before and after, so it is
  unchanged under every other store root;
- the constants are kept;
- the new version and its read have contents of their types;
- the store is typed, and the read's type facts hold.

The state after the act does not cover the arrival. `c`'s version is the
value of the literal 9, which no valuation changes, while its place holds 7. -/

namespace AtomicApart

def st : Cx := ({} : Cx).applyAll [.lit "nine" (u 9) u64, .declare "c" "c" "nine" "c0"]
def act : Act cx := .atomic "s" "s1" u64 "site"
def st' : Cx := st.perform act
def a : ArrivalAt cx := arriveCx [("c", o 9)]
def v : SValuation := val a [("s1", u 7)]

/-- Another strand wrote 7 where `s` is placed, which is `c`'s place. -/
def a' : ArrivalAt cx := { arriveCx [("c", o 9)] [] [("s", "c")] with store := storeOf [("c", o 7)] }
def v' : SValuation := val a' [("s1", u 7)]

/-- Each node an act makes has a content of its type. -/
def newTaken (st st' : Cx) (v : SValuation) : Bool :=
  (st'.nodes.filter fun n => !st.has n.name).all fun n =>
    (contentIn (evalAll cx v st') n.name).any fun h => typedHeld cx h n.ty

/-- Each fact an act adds is true at the arrival after it. -/
def newHold (st st' : Cx) (a : ArrivalAt cx) (v : SValuation) : Bool :=
  st'.facts.all fun f => st.facts.any (·.id == f.id) ||
    decideStated cx.toRelSetting (frameOf cx st' (evalAll cx v st') a.entry a.store a.history) f.stated

#guard covers st a v
#guard act.formedIn st && st.WellFormed
#guard a'.place "s" == some (pl "c")
#guard a'.store.get? (pl "c") == contentIn (evalAll cx v' st') "s1"
#guard a'.store.roots.map (·.1) == a.store.roots.map (·.1)
#guard constantsKept cx.toRelSetting a.store a'.store
#guard newTaken st st' v' && st'.nodes.length == st.nodes.length + 2
#guard storeTyped cx st' a'
#guard newHold st st' a' v'
-- ActTaken uses the incoming placement, with the new base already supplied.
#guard a'.store.get? (pl "c") == contentIn (evalAll cx v st') "s1" &&
  newTaken st st' v && newHold st st' a' v
#guard contentIn (evalAll cx v' st') "c0" == some (o 9)
#guard contentBad st' a' v'
-- `ActTaken` now asks that no root of the state reads under the object's
-- store root (`StoreRootApart`), which fails here.
#guard !storeRootApart st a (pl "c").root
#guard !decide (AtomicPlacement st a a' "s" (pl "c"))

/-- The object's state at a store root of its own, where another strand
wrote 7, `c` keeping 9. -/
def aOwn : ArrivalAt cx := { arriveCx [("c", o 9)] with store := storeOf [("c", o 9), ("s", o 7)] }
def vOwn : SValuation := val aOwn [("s1", u 7)]

#guard storeRootApart st a (pl "s").root
#guard decide (AtomicPlacement st a aOwn "s" (pl "s"))
#guard aOwn.store.get? (pl "s") == contentIn (evalAll cx vOwn st') "s1"
#guard storeTyped cx st' aOwn && newHold st st' aOwn vOwn
#guard covers st' aOwn vOwn

end AtomicApart

/-! ## A later allocation fills a root's missing version

The store stays empty at the dangling root. The literal and the read of
the other root both produce 7, independently of any new input. -/
namespace MissingAllocation

open MissingVersion

def literal : Act stSetting := .lit "old" (u 7) u64
def other : Act stSetting := .lit "other" (u 7) u64

def empty : St := {}
#guard empty.WellFormed && literal.formedIn empty &&
  covered (empty.perform literal) before (witness before [])
#guard literal.formedIn missing && other.formedIn missing
#guard covered (missing.perform other) before (witness before [])
#guard !covered (missing.perform literal) before (witness before [])
#guard !missing.nodeKinds && !missing.WellFormed
#guard !missing.WellFormed || !literal.formedIn missing ||
  covered (missing.perform literal) before (witness before [])

def source : St := { good with names := [("r", "r")] }
def dangling := source.setRoot "empty" "v old"
def here := arrive [("r", o 7)]
def input := witness here [("old", u 7)]

def readCovered (st : St) : Bool :=
  covered (st.valuesFor ["r"] (requests := some [])).1 here input

#guard source.WellFormed && covered source here input && readCovered source
#guard !dangling.nodeKinds && !dangling.WellFormed && covered dangling here input
#guard heldAt stSetting dangling here ["r"] && dangling.bindingsApart ["r"]
#guard (dangling.valuesFor ["r"] (requests := some [])).2.inputs.isEmpty
#guard !readCovered dangling
#guard !dangling.WellFormed || readCovered dangling

end MissingAllocation

/-! ## A branch expands a comparison over versions instead of values -/
namespace BranchOperands

def base : Cx := ({} : Cx).addNode "old" (.ver .base) u64
def comparison (st : Cx) (x : String) :=
  st.addNode "cmp" (.val (.row "<" [x, x])) T.bool
def bad := comparison base "old"
def good := comparison (base.readVer "v old" "old" []) "v old"
def edge : Act cx := .branch "cmp" false "edge"

#guard good.WellFormed && edge.formedIn good && (good.perform edge).WellFormed
#guard readsOlder bad.nodes && !bad.nodeKinds && !bad.WellFormed && edge.formedIn bad
#guard (bad.perform edge).facts.any fun f => !bad.readsValues f.stated
#guard !bad.WellFormed || !edge.formedIn bad || (bad.perform edge).WellFormed

end BranchOperands

/-! ## A whole-version read supplies a counted loop's operand

Reading V reuses B. The edge compares it with the upper endpoint and
the header uses it as the lower endpoint. Only B's node kind varies. -/
namespace WholeVersionOperand

def input (k : NodeKind) : St :=
  let st := ({} : St).addNode "B" k u64
  let st := st.addNode "U" (.ver .base) u64
  let st := st.addNode "V" (.ver (.value "B")) u64
  { st with roots := [("i", "V"), ("upper", "U")], names := [("i", "i"), ("upper", "upper")] }

def bad := input (.ver .base)
def good := input (.val .own)
def edge : Act stSetting := .binder "i" "upper" true "edge"
def loop : HeaderInfo :=
  { name := "L", writes := [("j", { path := [] })],
    counted := some { name := "j", root := "j", value := "L j value", ver := "L j version",
                      lower := "i", upper := "upper", next := "j next" } }
def atHeader (st : St) := header stSetting (fun _ _ => false) st loop

def usesB (st : St) : Bool :=
  (st.perform edge).facts.any (fun f => f.source == .header &&
    f.stated.same (.rel (.cmp .lt (n "B") (n "v U")))) &&
  (atHeader st).facts.any fun f => f.source == .header &&
    f.stated.same (.rel (.cmp .le (n "B") (n "L j value")))

#guard good.WellFormed && edge.formedIn good && loop.formedIn good []
#guard usesB good && (good.perform edge).WellFormed && (atHeader good).WellFormed
#guard readsOlder bad.nodes && !bad.nodeKinds && !bad.WellFormed
#guard edge.formedIn bad && loop.formedIn bad []
#guard usesB bad && !(bad.perform edge).readsValues (.rel (.cmp .lt (n "B") (n "v U")))
#guard !bad.WellFormed || !edge.formedIn bad || (bad.perform edge).WellFormed
#guard !bad.WellFormed || !loop.formedIn bad [] || (atHeader bad).WellFormed

end WholeVersionOperand

/-! ## The invariant of the object's type reads an unbound name -/
namespace AtomicInvariant

def bad : StateSetting :=
  { cx with carriedClause := fun _ => ("w", .rel (.cmp .eq (n "free") (lit 0))) }
def act : Act bad := .atomic "obj" "obj1" T.pair "site"
def control : Act cx := .atomic "obj" "obj1" T.pair "site"

#guard control.formedIn ({} : Cx) && (({} : Cx).perform control).WellFormed
#guard (({} : Cx).perform control).facts.any (·.source == .atomic)
#guard !act.formedIn ({} : State bad)
#guard !act.formedIn ({} : State bad) || (({} : State bad).perform act).WellFormed
#guard !(({} : State bad).perform act).facts.any (·.source == .atomic)
-- A node with the free name cannot supply a missing declaration.
#guard !act.formedIn (({} : State bad).addValue "free" (.lit (u 0)) u64)

def withConst : StateSetting :=
  { cx with carriedClause := fun _ => ("w", .rel (.cmp .le (.field (n "w") "lo") (n "N"))) }
def bounded : Act withConst := .atomic "obj" "obj1" T.pair "site"
#guard bounded.formedIn ({} : State withConst)
#guard (({} : State withConst).perform bounded).WellFormed
#guard (({} : State withConst).perform bounded).facts.any fun f =>
  f.source == .atomic && f.stated.names.contains "v obj1" && f.stated.names.contains "N"

end AtomicInvariant

/-! ## The fixture's predicate for a pair and its selected field -/
namespace PairParts

def bad : Owned := .agg false 0 (Parts.ofList [some (arrV [0]), some (u 2), some (u 0)])
def loIsWord (w : Owned) : Bool :=
  (w.at? [0]).all fun z => cxTyped z u64

#guard cxTyped (pairV 1 2 0) T.pair && loIsWord (pairV 1 2 0)
#guard !cxTyped bad T.pair && !loIsWord bad
#guard (walkPath cx (fun _ => none) bad T.pair [.field "lo"]).any fun p =>
  p.1 == [0] && asT p.2 == u64
#guard !cxTyped bad T.pair || loIsWord bad

def singleton (w : Owned) : Owned := .fullArray [w]
def branchWith (w : Owned) : Owned := .agg false 1 (Parts.ofList [some (u 1), some w])

#guard cxTyped (singleton (pairV 1 2 0)) (T.arr T.pair) && cxTyped (branchWith (u 2)) T.insn
#guard !cxTyped (singleton bad) (T.arr T.pair)
#guard !cxTyped (branchWith (arrV [0])) T.insn

end PairParts

/-! ## ValueActsCovered: a read that names an older value with no content

A read of a version along a path that an older value of the state already
reads names that value again (`readVer`) and publishes its type's facts
over it, which ask that it has a content. A read that names an older value
makes no node, so `NewNodesTaken` asks nothing of it, and `ActTaken` asked
of a read besides only that its root is valid and that it is a version
read. The state below is well formed and holds the read `r1` of `a`'s
version at `i` with no fact over it. At the arrival `i` is 5 and `a` holds
two elements, so `r1` has no content and the arrival is covered. The read
of `a` at `i` names `r1` again, and the state after it does not cover the
arrival. `r1` is an old node, so every valuation that keeps the old
contents (`ActOutput`) gives it none. `ActTaken` now asks that the value a
read names has a content: the read was made, so its value exists. -/

namespace ReusedReadNoContent

def st0 : Cx := (stateAtEntry cx (sigOf [("a", .arr u64, false)])).perform (.own "i" u64)
def st : Cx := { st0 with nodes := ⟨"r1", .val (.read "entry a" [.index "i"]), u64⟩ :: st0.nodes }
def a : ArrivalAt cx := arriveCx [("a", .owned (arrV [1, 2]))]
def v : SValuation := val a [("entry a", arrV [1, 2])] [("i", o 5)]
def act : Act cx := .read "x" "a" [.index "i"]

#guard st.WellFormed
#guard covers st a v
#guard act.formedIn st
-- What `ActTaken` asked first: no node is new, the root is no formal, and
-- the read is a version read.
#guard (st.perform act).nodes.length == st.nodes.length
#guard formalValid st a "a" && st.versionRead "a" [.index "i"]
#guard (st.perform act).canon "x" == "r1"
#guard (probs (st.perform act) a v).any (·.endsWith "names a value with no content")
-- What `ActTaken` asks now fails here.
#guard (contentIn (evalAll cx v (st.perform act)) ((st.perform act).canon "x")).isNone
-- With `i` at 1 the value has a content and the state after the read covers the arrival.
def v1 : SValuation := val a [("entry a", arrV [1, 2])] [("i", o 1)]
#guard covers st a v1
#guard (contentIn (evalAll cx v1 (st.perform act)) ((st.perform act).canon "x")).isSome
#guard covers (st.perform act) a v1

end ReusedReadNoContent

/-! ## ValueActsCovered: a formal's version that holds another extent

A formal's version agrees with the store only at the positions its relations
observe, which are evaluated from the frozen parameters and the named
constants. `versionRead` compared a subscript with a row's position by the
entry version of its name alone. The state below is well formed and has a version
named as the entry version of the constant `N`, which is no parameter of the
formal. The row `p^[N]` observes position 8, outside the array, while the
subscript `i` reads that version and holds 1. Position 1 of the store has
grown from one element to two since entry, so the arrival is covered. Forming
a reference to `p^[i]` measures the extent 2 in the store, and the length of
the reference was measured of the version's read, which is 1. A position that
a constant names now grants no read of the version (`positionMatches`), so
the value measured is an input of its own, which `independentRead` gives the
store's content. An input that holds what the version does is no such read.
Where `versionRead` grants the version's read, the version has the store's
content along the path, and piece 1 proves it (`version_read`,
`slot_read`). -/

namespace FormalExtent

def rowsV (xs : List (List Int)) : Owned := .fullArray (xs.map arrV)
def refTy : T := T.ref (T.arr u64)
def st0 : Cx := entryRoots cx (sigOf [("p", T.ref (T.arr (T.arr u64)), true)])
def observed : Cx :=
  { st0 with known := st0.known.map fun (r, d) => (r, { d with reads := [{ path := [.index "N"] }] }) }
def st : Cx := (observed.addNode (entryVerName "N") (.ver .base) u64).addValue "i" (.read (entryVerName "N") []) u64
def before : ArrivalAt cx :=
  { arriveCx [("p", .ref (pl "xs")), ("xs", .owned (rowsV [[3], [3]]))] [] [("p^", "xs")] with
    history := [rootOf "p"] }
def later : ArrivalAt cx :=
  { before with store := storeOf [("p", .ref (pl "xs")), ("xs", .owned (rowsV [[3], [3, 7]]))] }
def path : SPath := [.index "i"]
/-- The valuation under which the value the formation measures, where it is an
input of its own, holds the elements `xs`. -/
def v (a : ArrivalAt cx) (xs : List Int) : SValuation :=
  val a [(entryVerName "p^", rowsV [[3], [3]]), (entryVerName "N", u 1)]
    [(st.formationTarget "ref", .owned (arrV xs))]
def act (k : Int) : Act cx := .form "ref" "p^" path refTy (some (lit k))
def newTyped (k : Int) (a : ArrivalAt cx) (xs : List Int) : Bool :=
  let out := st.perform (act k)
  out.nodes.all fun n => st.has n.name ||
    (contentIn (evalAll cx (v a xs) out) n.name).any fun h => typedHeld cx h n.ty
/-- What `ActTaken` asks of the formation at an arrival. -/
def taken (k : Int) (a : ArrivalAt cx) (xs : List Int) : Bool :=
  newTyped k a xs && formalValid st a "p^" && extentAt cx st (v a xs) a "p^" path refTy (some (lit k)) &&
    independentRead cx st (v a xs) a (st.formationTarget "ref") "p^" path

#guard st.WellFormed && (act 2).formedIn st && !st.versionRead "p^" path
#guard covers st before (v before [3]) && covers st later (v later [3, 7])
-- The formation is covered before the element grows and after.
#guard taken 1 before [3] && covers (st.perform (act 1)) before (v before [3])
#guard taken 2 later [3, 7] && covers (st.perform (act 2)) later (v later [3, 7])
#guard sameHeld (contentIn (evalAll cx (v later [3, 7]) (st.perform (act 2))) "length ref") (some (o 2))
-- An input that holds what the version does gives the length 1.
#guard newTyped 2 later [3] && extentAt cx st (v later [3]) later "p^" path refTy (some (lit 2))
#guard factBad (st.perform (act 2)) later (v later [3])
#guard !independentRead cx st (v later [3]) later (st.formationTarget "ref") "p^" path

end FormalExtent

/-! ## UntouchedKeepsCovered: what another strand's step may write

Between two arrivals of one activation, other strands step. `SymRun.others`
keeps a run at its point across such a step where it leaves what the state
reads untouched (`untouchedB`): an ordinary root's place and the places of a
formal referent's capture. A write to
another strand's binding, with that strand's events added to the history,
leaves the state covering the arrival. A write to a root's place or to a
captured place does not, and neither does a write to another strand's
binding that the state also gives a root of its own there: a second
description cannot take in the other strand's write. A fact may name a
reference value but, in a well-formed state, cannot read through it, so a
write to that value's target, or a change of its validity, touches nothing.
The last instance has the reference parameter's own root out of scope: the
comparison takes the capture from the state, as the cover does. -/

namespace OtherStrandWrites

/-- A binding of another strand's activation. -/
def bY : Place := ⟨.binding ([1], 0) "y", []⟩

/-- A store with the parameter `x`, the reference parameter `p` to `obj`, and
the other strand's `y`. -/
def storeWith (x obj y : Held) : Store :=
  { roots := (storeOf [("x", x), ("p", .ref (pl "obj")), ("obj", obj)]).roots ++ [(bY.root, y)] }

def st : Cx := stateAtEntry cx (sigOf [("x", u64, false), ("p", T.ref T.pair, true)])
def before : Store := storeWith (o 1) (.owned (pairV 1 2 0)) (o 4)
def a : ArrivalAt cx := { arriveCx [] [] [("p^", "obj")] with store := before, entry := before }
def v : SValuation := val a [("entry x", u 1), ("entry p^", pairV 1 2 0)]

#guard covers st a v

-- (a) The other strand writes its own binding and records its events.
def aY : ArrivalAt cx := { a with store := storeWith (o 1) (.owned (pairV 1 2 0)) (o 5), history := [bY.root] }
#guard untouchedB cx st v a aY
#guard covers st aY v

-- (b) A write to the root `x`'s place.
def aX : ArrivalAt cx := { a with store := storeWith (o 2) (.owned (pairV 1 2 0)) (o 4) }
#guard !untouchedB cx st v a aX
#guard contentBad st aX v

-- (c) A write to the referent's captured place.
def aP : ArrivalAt cx := { a with store := storeWith (o 1) (.owned (pairV 1 3 0)) (o 4) }
#guard (coverPlaces cx st v a).contains (pl "obj")
#guard !untouchedB cx st v a aP

-- (d) The state gives the other strand's binding a root of its own, `w`.
def stD : Cx := stateAtEntry cx (sigOf [("x", u64, false), ("p", T.ref T.pair, true), ("w", u64, false)])
def aD : ArrivalAt cx := { a with place := fun r => if r == "w" then some bY else a.place r }
def vD : SValuation := val aD [("entry x", u 1), ("entry p^", pairV 1 2 0), ("entry w", u 4)]
#guard covers stD aD vD
def aD' : ArrivalAt cx := { aD with store := storeWith (o 1) (.owned (pairV 1 2 0)) (o 5) }
#guard !untouchedB cx stD vD aD aD'
#guard contentBad stD aD' vD

/-- A value `r`, a reference to the other strand's binding `y`, valid where
the history holds its root. -/
def rNode : SNode cx := { name := "r", kind := .val .own, ty := T.ref T.pair }
def readsR : Fact := { id := "reads r", cond := [], stated := .rel (.cmp .eq (n "r") (n "r")), source := .row }
def stR : Cx := { st with nodes := rNode :: st.nodes, facts := readsR :: st.facts }
def stN : Cx := { st with nodes := rNode :: st.nodes }
def vR : SValuation := { v with own := fun x => if x == "r" then some (.ref bY) else v.own x }
def aR : ArrivalAt cx := { a with history := [rootOf "r"] }
def aR' : ArrivalAt cx := { aR with store := storeWith (o 1) (.owned (pairV 1 2 0)) (o 5) }

-- (e) A fact names `r`, and another strand writes its target: untouched,
-- and the state with `r` still covers the arrival.
#guard stR.WellFormed && untouchedB cx stR vR aR aR'
#guard covers stN aR vR && covers stN aR' vR
-- (f) A fact that would read `y` through `r` is no fact of a well-formed state.
def throughR : Fact :=
  { readsR with stated := .rel (.cmp .eq (.field (.deref (n "r")) "lo") (.field (.deref (n "r")) "lo")) }
#guard !({ st with nodes := rNode :: st.nodes, facts := throughR :: st.facts } : Cx).WellFormed
-- (g) Only the history changes, and `r` is no longer valid: untouched, and
-- still covered.
def aRh : ArrivalAt cx := { aR with history := [] }
#guard cx.refValid aR.history (rootOf "r") && !cx.refValid aRh.history (rootOf "r")
#guard untouchedB cx stR vR aR aRh && covers stN aRh vR

/-- The state after the reference parameter's own root has left scope. The
referent's root stays, and a row observes its whole content. -/
def stO : Cx := { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [] }] }) }
def stL : Cx := stO.perform (.leave "p")
/-- An arrival that gives the root that left no place. -/
def aL : ArrivalAt cx := { a with place := fun r => if r == "p" then none else a.place r }
def vL : SValuation := { v with place := aL.place }
def aL' : ArrivalAt cx := { aL with store := aP.store }

-- (h) Another strand writes the referent: the state no longer covers the
-- arrival, so the write touches it, although the arrival gives the
-- parameter no place to read the capture from.
#guard stL.WellFormed && (stL.formal? "p^").isSome
#guard covers stL aL vL
#guard contentBad stL aL' vL
#guard !untouchedB cx stL vL aL aL'

end OtherStrandWrites

/-! ## EdgeActsCovered: a truth row's operand of another type than the truth type

A branch on a truth row's result states the row's combination of what its
operands state, and an operand no row made states that it holds the variant
`True` (`State.statedBy`). At an operand of another enumeration that is no
relation with a truth value: `insn` has no variant `True`, though its
variant 1 with no part is the machine value of `true`. The row's result is
a truth value, so the edge is taken, and the relation it adds holds in no
frame. The contents are a literal's and its negation's, so no valuation
helps. A truth row's formation, and a well-formed state's nodes, now ask
that each operand has the truth type, which the row's operand types give
[OP-17]. -/
namespace TruthOperand

/-- `cx` with the truth row `not`. -/
def withNot : StateSetting :=
  { cx with
    rowTruth := fun r => if r == "not" then some .bnot else none
    apply := fun r ws => match r, ws with
      | "not", [w] =>
        if w = Owned.bool true then some (Owned.bool false)
        else if w = Owned.bool false then some (Owned.bool true) else none
      | _, _ => tApply r ws }

/-- The state with the operand `c`, a value of type `ty` that holds `true`. -/
def operand (ty : T) : State withNot := ({} : State withNot).perform (.lit "c" (Owned.bool true) ty)
def negation : Act withNot := .row "r" "not" ["c"] T.bool
def st (ty : T) : State withNot := (operand ty).perform negation
def edge : Act withNot := .branch "r" false "edge"
def a : ArrivalAt withNot :=
  { store := storeOf [], entry := storeOf [], history := ([] : List Root), place := fun _ => none, took := fun _ => none }
def v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
def problemsOf (st : State withNot) : List String := (checkCovers withNot st a v (fun _ => "")).problems

-- At either type the operand and the row's result are values of their types,
-- and `ActTaken` holds of the edge: the condition holds `false`.
#guard cxTyped (Owned.bool true) T.insn && cxTyped (Owned.bool true) T.bool
#guard [T.insn, T.bool].all fun ty => (problemsOf (st ty)).isEmpty && edge.formedIn (st ty) &&
  sameHeld (contentIn (evalAll withNot v (st ty)) "r") (some (.owned (Owned.bool false)))
#guard (problemsOf ((st T.insn).perform edge)).any (·.startsWith "the fact edge")
#guard !negation.formedIn (operand T.insn)
#guard !(st T.insn).WellFormed
-- With an operand of the truth type the edge's fact holds.
#guard negation.formedIn (operand T.bool) && (st T.bool).WellFormed
#guard (problemsOf ((st T.bool).perform edge)).isEmpty && ((st T.bool).perform edge).facts.any (·.id == "edge")

end TruthOperand

/-! ## EdgeActsCovered: a counted binder of a named constant's name

The binder's edge reads the binder and the upper endpoint by `valuesFor`,
whose statement (`ValuesForCovered`) takes that no name it reads is a named
constant's (`State.bindingsApart`), as TYPE-6 separates the two. The edge's
formation asked only that both names are in scope, so an edge whose binder
is named `N` was formed where the reads it makes have no statement. It now
asks that they are apart from the constants. -/
namespace BinderConstant

def st (x : String) : Cx := (stateAtEntry cx (sigOf [])).applyAll
  [.lit "zero" (u 0) u64, .declare x x "zero" "x0", .lit "five" (u 5) u64, .declare "n" "n" "five" "n0"]
def edge (x : String) : Act cx := .binder x "n" true "edge"
def a (x : String) : ArrivalAt cx := arriveCx [(x, o 0), ("n", o 5)]

#guard ["N", "i"].all fun x => (st x).WellFormed && covers (st x) (a x) (val (a x) []) &&
  heldAt cx (st x) (a x) [x, "n"]
#guard (cx.constant "N").isSome && !(st "N").bindingsApart ["N", "n"]
#guard !(edge "N").formedIn (st "N")
-- A binder of another name is formed, and its edge's fact holds.
#guard (st "i").bindingsApart ["i", "n"] && (edge "i").formedIn (st "i")
#guard covers ((st "i").perform (edge "i")) (a "i") (val (a "i") []) &&
  ((st "i").perform (edge "i")).facts.any (·.source == .header)

end BinderConstant

/-! ## StoreChangeKeepsCovered: a write and a new binding

A change of the store keeps an arrival covered where it keeps what each
root's agreement reads. A write leaves its own root out: the root's place
holds new content, which the old version does not have, while every other
root still agrees with the store and the facts, which read values, still
hold. A write of a part another root's referent observes breaks that root's
agreement. A new binding leaves no root out: put where no root is placed,
the old state still covers the arrival, and put over a root's place it does
not. -/
namespace StoreFrame

/-- A parameter `x`, and `p`, whose referent's `hi` a requirement reads. -/
def st : Cx := stateAtEntry cx (sigOf [("x", u64, false), ("p", T.ref T.pair, true)]
  [.rel (.cmp .le (n "x") (lit 3)), .rel (.cmp .le (.field (deref "p") "hi") (lit 9))])
def a : ArrivalAt cx :=
  { arriveCx [("x", o 1), ("p", .ref (pl "obj")), ("obj", .owned (pairV 1 2 0))] [] [("p^", "obj")] with
    history := [rootOf "p"] }
def v (a : ArrivalAt cx) : SValuation := val a [("entry x", u 1), ("entry p^", pairV 1 2 0)]

/-- The arrival after a put at a place. -/
def putAt (a : ArrivalAt cx) (p : Place) (h : Held) : ArrivalAt cx :=
  { a with store := (a.store.put p (some h)).getD { roots := [] } }
/-- The place of a part of the referent. -/
def part (i : Nat) : Place := { pl "obj" with path := [i] }

#guard st.WellFormed && covers st a (v a) && (st.formal? "p^").isSome
-- A write of `x`, left out: only the root `x` does not agree.
#guard apart st a "x" (pl "x")
#guard !(covers st (putAt a (pl "x") (o 2)) (v a)) &&
  (probs st (putAt a (pl "x") (o 2)) (v a)).all (·.startsWith "the root x ")
-- A write of the referent's `lo`, which nothing observes, keeps every root's agreement.
#guard apart st a "x" (part 0) && covers st (putAt a (part 0) (o 7)) (v a)
-- A write of the observed `hi`: the root `p^` no longer agrees.
#guard !apart st a "x" (part 1)
#guard (probs st (putAt a (part 1) (o 7)) (v a)).any (·.startsWith "the root p^ ")

/-- The arrival with a new root `w` placed at `p`, which holds `h`. -/
def placed (p : Place) (h : Held) : ArrivalAt cx :=
  { putAt a p h with place := fun r => if r == "w" then some p else a.place r }
/-- `FreshPlacement`, decided. -/
def freshPlace (p : Place) : Bool := st.roots.all fun r => (a.place r.1).all fun q => !q.overlaps p

#guard freshPlace (pl "w") && covers st (placed (pl "w") (o 5)) (v (placed (pl "w") (o 5)))
#guard !freshPlace (pl "x") && contentBad st (placed (pl "x") (o 5)) (v (placed (pl "x") (o 5)))

end StoreFrame

/-! ## JoinBoundsHold: a form whose place's value also selects an element

The fork holds `x + a[x] <= 3`. The value of `x` is an atom of its own with
the coefficient 1, and the subscript of the element the other atom reads.
STATE-4 puts the joined value `v` in place of `x0`, a value of the form, and
`a[x0]` is a value of its own, which the form keeps. The join put `v` in place
of `x0` in both atoms, so the form it carried, `v + a[v] <= 3`, read another
element of `a`, which no fact bounds: the margin 0 accounts only for how far
`x` moved. The input taken sets `x` from 1 to 0, and `a` is `[9, 0]`, so
`v + a[v]` is 9. The join now replaces an atom only where the atom itself is
the value (`Lin.rename`). -/

namespace SubscriptForm

open UntakenValue (cxI CxI)

def sigS : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false), ("a", T.arr u64, false)] : List (String × T × Bool)),
    contract := { params := ["x", "a"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : CxI :=
  (((stateAtEntry cxI sigS).applyAll [.read "vx" "x" [], .read "va" "a" []]).addFact
    "low" [] (.rel (.cmp .ge (n "vx") (lit 1))) .branch).addFact
    "sum" [] (.rel (.cmp .le (.add (n "vx") (.index (n "va") (n "vx"))) (lit 3))) .branch
def moved : CxI := fork.applyAll [.lit "zero" (u 0) u64, .write "x" [] (.value "zero") "x1"]
def joined : CxI := join cxI "J" fork [moved, fork]

/-- An arrival that took the first input. -/
def a : ArrivalAt cxI :=
  { store := storeOf [("x", o 0), ("a", .owned (arrV [9, 0]))],
    entry := storeOf [("x", o 1), ("a", .owned (arrV [9, 0]))], history := ([] : List Root),
    place := fun r => some (pl r), took := fun j => if j == "J" then some 0 else none }
def v : SValuation :=
  { base := fun x => [("entry x", u 1), ("entry a", arrV [9, 0])].lookup x, own := fun _ => none, took := a.took,
    place := a.place }

def probsS (st : CxI) : List String := (checkCovers cxI st a v (fun _ => "")).problems
def carriedTrue (st : CxI) : List Bool := st.carried.map fun c =>
  decideStated cxI.toRelSetting (frameOf cxI st (evalAll cxI v st) a.entry a.store a.history) (.rel c.rel)

#guard fork.WellFormed && moved.WellFormed && joinFormed "J" fork [moved, fork]
#guard !basisContradictory cxI moved && fork.carried.isEmpty
#guard (probsS moved).isEmpty
-- The form still reads the element at the fork's value of `x`, and is true.
#guard joined.carried.any fun c => c.rel.names.contains "va" && c.rel.names.contains "vx"
#guard (carriedTrue joined).all id
-- With the joined value in the subscript too, it is false.
def inside : Rel := .cmp .le (.add (n "J x value") (.index (n "va") (n "J x value"))) (lit 3)
#guard joined.has "J x value"
#guard decideStated cxI.toRelSetting
  (frameOf cxI joined (evalAll cxI v joined) a.entry a.store a.history) (.rel inside) == false

end SubscriptForm

/-! ## JoinBoundsHold: a const whose place holds another value than it folds to

A fact's product is an affine form by the integer the const folds to
[REL-2], while the frame reads the const's place in the store where the
store has one. The fork holds `N * y <= x` with `N` folding to 8. In a store
whose place for `N` holds 0 that fact is true at every `x`, and the form
`8 * y - x <= 0` the join carries is not. An activation's entry store holds
each const's own value (`EntryArrival`), and no step changes it, so
`JoinBoundsHold` and `JoinKeepsCovered` now take that the arrival's stores
hold each const at its folded value (`ConstantsInStore`), which this
arrival's do not (`stores_apart`). -/

namespace FoldedConst

open UntakenValue (cxI CxI)

def sigF : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false), ("y", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x", "y"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : CxI :=
  (((stateAtEntry cxI sigF).applyAll [.read "vx" "x" [], .read "vy" "y" []]).addFact
    "small" [] (.rel (.cmp .le (n "vx") (lit 2))) .branch).addFact
    "scaled" [] (.rel (.cmp .le (.mul (n "N") (n "vy")) (n "vx"))) .branch
def moved : CxI := fork.applyAll [.lit "two" (u 2) u64, .write "x" [] (.value "two") "x1"]
def joined : CxI := join cxI "J" fork [moved, fork]

/-- A store whose place for `N` holds `k`, with `x` and `y`. -/
def storeN (k x y : Int) : Store :=
  { roots := (.constant "N", o k) :: (storeOf [("x", o x), ("y", o y)]).roots }

/-- An arrival that took the first input, with `x` at 1 at entry. -/
def a (k y : Int) : ArrivalAt cxI :=
  { store := storeN k 2 y, entry := storeN k 1 y, history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "J" then some 0 else none }
def v (k y : Int) : SValuation :=
  { base := fun x => [("entry x", u 1), ("entry y", u y)].lookup x, own := fun _ => none, took := (a k y).took,
    place := (a k y).place }

def probsF (st : CxI) (k y : Int) : List String := (checkCovers cxI st (a k y) (v k y) (fun _ => "")).problems
def carriedTrue (st : CxI) (k y : Int) : List Bool := st.carried.map fun c =>
  decideStated cxI.toRelSetting
    (frameOf cxI st (evalAll cxI (v k y) st) (a k y).entry (a k y).store (a k y).history) (.rel c.rel)

#guard fork.WellFormed && moved.WellFormed && joinFormed "J" fork [moved, fork]
#guard !basisContradictory cxI moved
#guard joined.carried.any fun c => c.rel.names.contains "vy"
-- `N`'s place holds 0: the input covers the arrival, and a carried form is false.
#guard (probsF moved 0 5).isEmpty && (carriedTrue joined 0 5).any (!·)
-- `N`'s place holds 8, as it folds: the input covers no arrival at `y` 5, and
-- at `y` 0 every carried form is true.
#guard !(probsF moved 8 5).isEmpty
#guard (probsF moved 8 0).isEmpty && !(carriedTrue joined 8 0).isEmpty && (carriedTrue joined 8 0).all id

/-! The theory step of `cxI` folds `N` too. `StateLaws.theory_sound` and
`StateLaws.sup_holds` ranged over every frame, and fail of it in the frame of
the first arrival: three relations true there are contradictory with `N` as
8, and `theorySup` bounds `vy` by 1 where it is 5. Both laws now take
`ConstantsRead` of the frame, which this frame does not meet. The derivation
of `cxI` finds `positive`, which covers that arrival, contradictory, so
`DerivesSound` and `ContradictoryHasNoArrival` take `ConstantsInStore` too. -/

def frame0 : RelFrame cxI.toRelSetting :=
  frameOf cxI moved (evalAll cxI (v 0 5) moved) (a 0 5).entry (a 0 5).store (a 0 5).history
def scaled (k : Int) : List Rel := [.cmp .le (.mul (n "N") (n "vy")) (lit k), .cmp .ge (n "vy") (lit 0)]
def refuted : List Rel :=
  [.cmp .le (.mul (n "N") (n "vy")) (n "vx"), .cmp .le (n "vx") (lit 2), .cmp .ge (n "vy") (lit 1)]
def positive : CxI := moved.addFact "positive" [] (.rel (.cmp .ge (n "vy") (lit 1))) .branch

#guard cxI.theoryContra refuted && refuted.all (evalRel cxI.toRelSetting frame0 · == some true)
#guard cxI.theorySup (scaled 8) (n "vy") == some 1 && (scaled 8).all (evalRel cxI.toRelSetting frame0 · == some true)
#guard evalRel cxI.toRelSetting frame0 (.cmp .le (n "vy") (.lit 128 true 1)) == some false
#guard (probsF positive 0 5).isEmpty && ObligationProblem.derives (σ := cxI) positive .falsum

/-- The first arrival's stores hold `N` at 0, and it folds to 8. -/
theorem stores_apart : ¬ ConstantsInStore cxI.toRelSetting frame0 := by
  intro h
  have hn : cxI.toRelSetting.constant "N" = some (u64, some 8) := rfl
  obtain ⟨b, s, he⟩ := (h "N" _ _ hn).2 8 (o 0) rfl rfl
  have hz : (0 : Int) = 8 := congrArg (fun h : Held => match h with | .owned (.int _ _ z) => z | _ => 0) he
  exact absurd hz (by decide)

/-! With a theory step that folds no const, which reads `N * y` as no bound,
neither law fails in that frame, and the join still carries the false form.
So the join's own folding needs the premise on the stores. -/

def unfolded : RelSetting := { RelProbe.setting with constant := fun _ => none }
def cxP : StateSetting := cxWith tRowCmp (ObligationProblem.contra unfolded) (ObligationProblem.sup unfolded)

def sigP : EntrySig cxP :=
  { fn := "f", params := ([("x", u64, false), ("y", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x", "y"], result := "result", requires := [], ensures := [] }, ctx := {} }
def forkP : State cxP :=
  (((stateAtEntry cxP sigP).applyAll [.read "vx" "x" [], .read "vy" "y" []]).addFact
    "small" [] (.rel (.cmp .le (n "vx") (lit 2))) .branch).addFact
    "scaled" [] (.rel (.cmp .le (.mul (n "N") (n "vy")) (n "vx"))) .branch
def movedP : State cxP := forkP.applyAll [.lit "two" (u 2) u64, .write "x" [] (.value "two") "x1"]
def joinedP : State cxP := join cxP "J" forkP [movedP, forkP]
def aP (k y : Int) : ArrivalAt cxP :=
  { store := storeN k 2 y, entry := storeN k 1 y, history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "J" then some 0 else none }
def carriedTrueP (k y : Int) : List Bool := joinedP.carried.map fun c =>
  decideStated cxP.toRelSetting
    (frameOf cxP joinedP (evalAll cxP (v k y) joinedP) (aP k y).entry (aP k y).store (aP k y).history) (.rel c.rel)

#guard !cxP.theoryContra refuted && (cxP.theorySup (scaled 8) (n "vy")).isNone
#guard forkP.WellFormed && movedP.WellFormed && joinFormed "J" forkP [movedP, forkP]
#guard !basisContradictory cxP movedP && movedP.carried.isEmpty
#guard (checkCovers cxP movedP (aP 0 5) (v 0 5) (fun _ => "")).problems.isEmpty && (carriedTrueP 0 5).any (!·)
#guard !(carriedTrueP 8 0).isEmpty && (carriedTrueP 8 0).all id

end FoldedConst

/-! ## The check of the forms a state carries

A carried form is no fact, so `checkCovers` says nothing of it. The state here
covers its arrival, `x` at 5, with every fact true, and carries one form
written by hand: `checkCarried` reports a false one, by its name, and
`checkCovers` finds nothing in either state. -/

namespace CarriedChecked

def carrying (k : Int) : Cx :=
  { (({} : Cx).applyAll [.lit "five" (u 5) u64, .declare "x" "x" "five" "x0", .read "vx" "x" []]) with
    carried := [{ id := "J carries 0", rel := .cmp .le (n "five") (lit k) }] }
def a : ArrivalAt cx := arriveCx [("x", o 5)] []
def v : SValuation := val a [] []

#guard (carrying 4).WellFormed && (carrying 5).WellFormed && !(carrying 4).facts.isEmpty
#guard (checkCovers cx (carrying 4) a v (fun _ => "")).problems.isEmpty
#guard checkCarried cx (carrying 4) a v == ["the carried form J carries 0 is not true"]
#guard (checkCovers cx (carrying 5) a v (fun _ => "")).problems.isEmpty && (checkCarried cx (carrying 5) a v).isEmpty

end CarriedChecked

/-! ## JoinBoundsHold: a fork whose alias names a version of an input

The value of `x` at the fork is `one`, which the fork reads through its
aliases. Nothing asked that no node of the fork is an alias there, and here
its alias of `one`, a node of it, is `x1`, a version both inputs have. The join
takes `x1` for the place's value at the fork, and each input gives the form
`v - x1` a supremum from the range of the type of `x1`; but a version is no
value, so the bound the join records reads a name no frame gives a value. No
node of a well-formed state is an alias there, and `joinFormed` now asks it
of the fork. -/

namespace ForkAlias

open UntakenValue (cxI CxI)

def sigA : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def plain : CxI := (stateAtEntry cxI sigA).applyAll [.lit "one" (u 1) u64, .write "x" [] (.value "one") "x0"]
def renamed : CxI := { plain with aliases := [("one", "x1")] }
def first : CxI := plain.applyAll [.lit "two" (u 2) u64, .write "x" [] (.value "two") "x1"]
def second : CxI := first.applyAll [.lit "three" (u 3) u64, .write "x" [] (.value "three") "x2"]
def joined (fork : CxI) : CxI := join cxI "J" fork [first, second]

/-- An arrival that took the first input. -/
def a : ArrivalAt cxI :=
  { store := storeOf [("x", o 2)], entry := storeOf [("x", o 0)], history := ([] : List Root),
    place := fun r => some (pl r), took := fun j => if j == "J" then some 0 else none }
def v : SValuation :=
  { base := fun x => [("entry x", u 0)].lookup x, own := fun _ => none, took := a.took, place := a.place }
def probsA (st : CxI) : List String := (checkCovers cxI st a v (fun _ => "")).problems

#guard plain.WellFormed && !renamed.WellFormed && first.WellFormed && second.WellFormed
#guard !joinFormed "J" renamed [first, second] && joinFormed "J" plain [first, second]
#guard (probsA first).isEmpty
#guard (probsA (joined renamed)).any (·.startsWith "the fact J bound")
#guard (joined plain).facts.any (·.source == .join) && (probsA (joined plain)).isEmpty

end ForkAlias

/-! ## JoinBoundsHold: a bound whose name a fact of an input left out has

`JoinBoundsHold` spoke of the join's facts whose names no input holds. The
input left out here holds a fact named as the join's first bound, so that
bound is a fact of the join that is no fact of an input kept and of which
the statement says nothing. `joinFormed` kept the join's prefix off the
names of nodes and aliases only; it now keeps it off those of facts and
carried forms too, so the statement speaks of every bound the join
records. -/

namespace UnclaimedBound

open UntakenValue (cxI CxI)

def sigB : EntrySig cxI :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : CxI := stateAtEntry cxI sigB
def first : CxI := fork.applyAll [.lit "two" (u 2) u64, .write "x" [] (.value "two") "x1"]
def second : CxI := fork.applyAll [.lit "three" (u 3) u64, .write "x" [] (.value "three") "x2"]
def leftOut (id : String) : CxI := fork.addFact id [] (.rel (.cmp .le (lit 1) (lit 0))) .branch
def inputs (id : String) : List CxI := [first, second, leftOut id]
def joined (id : String) : CxI := join cxI "J" fork (inputs id)

/-- The bounds the statement speaks of. -/
def spoken (id : String) : List Fact := (joined id).facts.filter fun f =>
  f.source == .join && !(inputs id).any fun s => s.facts.any (·.id == f.id)

#guard (inputs "J bound 0").all (·.WellFormed) && !joinFormed "J" fork (inputs "J bound 0")
#guard (inputs "J bound 0").map (basisContradictory cxI) == [false, false, true]
#guard (joined "J bound 0").facts.any fun f => f.id == "J bound 0" && f.source == .join
#guard !(first.facts ++ second.facts).any (·.id == "J bound 0")
#guard !(spoken "J bound 0").any (·.id == "J bound 0")
-- The same inputs, where the fact has a name of its own.
#guard (inputs "absurd").all (·.WellFormed) && joinFormed "J" fork (inputs "absurd")
#guard (spoken "absurd").any (·.id == "J bound 0")

end UnclaimedBound

/-! ## JoinKeepsCovered: a measure whose value has another type in an input

A join gives a joined measure the type `u64` and its type's facts with no
condition, and takes it where each input has a value of that measure whose
type's facts it holds. An input's node of the measure can have any type: at
`i64` it holds a measure of -1, which `u64` does not. `measureRead` gives
each measure the type `u64`, which `joinFormed` now asks of the inputs. -/

namespace WideMeasure

def cxM : StateSetting :=
  { cx with toRelSetting := { RelProbe.setting with measure := fun _ _ _ => some (-1) } }
abbrev CxM := State cxM
def i64 : cxM.Ty := T.int 64 true

def sigM : EntrySig cxM :=
  { fn := "f", params := ([("s", T.arr u64, false)] : List (String × T × Bool)),
    contract := { params := ["s"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : CxM := stateAtEntry cxM sigM
def input (x ver : String) (xs : List Int) (ty : cxM.Ty) : CxM :=
  (fork.applyAll [.lit x (arrV xs) (T.arr u64), .write "s" [] (.value x) ver]).addValue
    ("len" ++ x) (.measure x "len") ty
def inputs (ty : cxM.Ty) : List CxM := [input "A" "s1" [1] ty, input "B" "s2" [2, 3] ty]
def joined (ty : cxM.Ty) : CxM := join cxM "J" fork (inputs ty)

def a : ArrivalAt cxM :=
  { store := storeOf [("s", .owned (arrV [1]))], entry := storeOf [("s", .owned (arrV []))],
    history := ([] : List Root), place := fun r => some (pl r), took := fun j => if j == "J" then some 0 else none }
def v : SValuation :=
  { base := fun x => [("entry s", arrV [])].lookup x, own := fun _ => none, took := a.took, place := a.place }
def probsM (st : CxM) : List String := (checkCovers cxM st a v (fun _ => "")).problems

#guard (inputs i64).all (·.WellFormed) && !joinFormed "J" fork (inputs i64)
#guard (inputs u64).all (·.WellFormed) && joinFormed "J" fork (inputs u64)
#guard (probsM (input "A" "s1" [1] i64)).isEmpty
#guard (joined i64).has "J s value.len" && (joined i64).WellFormed
#guard (probsM (joined i64)).any (·.startsWith "the fact")

end WideMeasure

/-! ## JoinKeepsCovered: a version of a range formal that a whole read reads

The join reads a root of a range formal by its capture (`.slot`), which
gives a content only at an index. An input that reads such a root's version
whole, and a measure of that read, gave the join a measured place whose own
read has no content. `readInto` makes no such read, and `joinFormed` now
asks that no input has one. -/

namespace WholeReadOfRange

def cxP : StateSetting :=
  { cx with toRelSetting := { RelProbe.setting with measure := fun _ _ _ => some 1 } }
abbrev CxP := State cxP

def sigP : EntrySig cxP :=
  { fn := "f", params := ([("s", T.ref (T.arr u64), true)] : List (String × T × Bool)),
    ranges := [("s", .contiguous)],
    contract := { params := ["s"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : CxP := stateAtEntry cxP sigP
def input (x ver : String) : CxP :=
  (((fork.addNode x (.val (.read "entry s^" [])) (T.arr u64)).addNode ver (.ver (.value x)) (T.arr u64)).setRoot
    "s^" ver).addValue ("len" ++ x) (.measure x "len") u64
def inputs : List CxP := [input "A" "s1", input "B" "s2"]
def joined : CxP := join cxP "J" fork inputs

def held : Held := .range (pl "xs").run [EqualExtents.slot 0, EqualExtents.slot 1]
def store : Store := storeOf [("xs", .owned (arrV [3, 7])), ("s", held)]
def a : ArrivalAt cxP :=
  { store, entry := store, history := ([rootOf "s"] : List Root),
    place := fun r => some (pl (if r == "s^" then "xs" else r)), took := fun j => if j == "J" then some 0 else none }
def v : SValuation :=
  { base := fun x => [("entry s^", projV [3, 7])].lookup x, own := fun x => [("&s", held)].lookup x,
    took := a.took, place := a.place }
def probsP (st : CxP) : List String := (checkCovers cxP st a v (fun _ => "")).problems

#guard sigP.formed && (fork.projectionOf "s^").isSome && (probsP fork).isEmpty
#guard inputs.all (·.WellFormed) && !joinFormed "J" fork inputs
#guard (probsP (input "A" "s1")).isEmpty
#guard joined.has "J s^ value.len" && joined.WellFormed
#guard (probsP joined).any (·.startsWith "the fact")
-- An input that writes an element of the same root, as a program does.
def written : CxP :=
  fork.applyAll [.lit "i" (u 0) u64, .lit "n" (u 5) u64, .write "s^" [.index "i"] (.value "n") "s1"]
#guard written.WellFormed && written.rootVer "s^" == some "s1" && joinFormed "J" fork [written, fork]
#guard !(join cxP "J" fork [written, fork]).has "J s^ value.len"

end WholeReadOfRange

/-! ## JoinKeepsCovered: a name of an entry version that only another input has

An ordinary root is compared with the activation's entry store wherever its
state has a node `entry x`. The join keeps the nodes of every input, so an
input that has a node of that name, where the fork and the input taken have
none, starts the comparison at the join. `x` is a local binding here, which
the entry store does not hold. No transfer after a function's entry makes a
node of that name (`State.fresh`), and `joinFormed` now asks it of what an
input has beyond the fork: it refuses these inputs and admits the same ones
with the node named `w`. -/

namespace EntryOfAnotherInput

def fork : Cx := ({} : Cx).applyAll [.lit "one" (u 1) u64, .declare "x" "x" "one" "x0"]
def other : Cx := fork.addNode "entry x" (.val .own) u64
def joined : Cx := join cx "J" fork [fork, other]

/-- An arrival that took the first input. -/
def a : ArrivalAt cx := { arriveCx [("x", o 1)] [("J", 0)] with entry := storeOf [] }
def v : SValuation := val a [] [("entry x", o 5)]

#guard fork.WellFormed && other.WellFormed && !joinFormed "J" fork [fork, other]
#guard joinFormed "J" fork [fork, fork.addNode "w" (.val .own) u64]
#guard covers fork a v
#guard joined.WellFormed && joined.rootVer "x" == some "x0"
#guard contentBad joined a v

end EntryOfAnotherInput

/-! ## STATE-4: the comparisons that a combination at the fork states

A fact states the comparison it is, each comparison a member of a
conjunction states, and the opposite of each comparison that its negation
is over: of the comparison itself, of each member of a disjunction and of a
negation, at any depth. The fork holds `x <= y` and `y <= 9` in one fact, in
each of the forms of `stating`, and one input sets `x` no higher and `y` no
lower: the join carries `x <= y` and records it of the joined values. The
relations of `silent` state neither comparison: the same fork with one of
them covers an arrival with `x` above `y`, and its join gives no form over
both joined values. -/

namespace CombinedFact

open UntakenValue (cxI CxI)
open ConditionalFact (sigC both)

def le : Rel := .cmp .le (n "vx") (n "vy")
def low : Rel := .cmp .le (n "vy") (lit 9)
def above : Rel := .cmp .gt (n "vx") (n "vy")
def far : Rel := .cmp .gt (n "vy") (lit 9)
def no (r : Rel) : Rel := .truth1 .bnot r

def stating : List Rel :=
  [.truth2 .band le low, .truth2 .band low (.truth2 .band low le), no above, no (.truth2 .bor above far),
    no (no le), .truth2 .band low (no (.truth2 .bor far above))]
def silent : List Rel :=
  [.truth2 .bor le low, .truth2 .bxor le low, no (.truth2 .band above far), no (no (.truth2 .bor le low)),
    no (.truth2 .bxor above low)]

def fork (r : Rel) : CxI :=
  ((((stateAtEntry cxI sigC).applyAll [.read "vx" "x" [], .read "vy" "y" []]).addFact
    "xLow" [] (.rel (.cmp .ge (n "vx") (lit 2))) .branch).addFact
    "yHigh" [] (.rel low) .branch).addFact
    "ordered" [] (.rel r) .branch
def moved (r : Rel) : CxI :=
  (((fork r).applyAll [.own "a" u64, .write "x" [] (.value "a") "x1", .own "b" u64,
    .write "y" [] (.value "b") "y1"]).addFact
    "aLow" [] (.rel (.cmp .le (n "a") (lit 2))) .branch).addFact
    "bHigh" [] (.rel (.cmp .ge (n "b") (lit 9))) .branch
def joined (r : Rel) : CxI := join cxI "J" (fork r) [moved r, fork r]

/-- An arrival that took the second input. -/
def a (x y : Int) : ArrivalAt cxI :=
  { ConditionalFact.a with store := storeOf [("x", o x), ("y", o y)], entry := storeOf [("x", o x), ("y", o y)] }
def v (x y : Int) : SValuation :=
  { ConditionalFact.v with base := fun z => [("entry x", u x), ("entry y", u y)].lookup z }
def probs (st : CxI) (x y : Int) : List String := (checkCovers cxI st (a x y) (v x y) (fun _ => "")).problems

#guard (stating ++ silent).all fun r => joinFormed "J" (fork r) [moved r, fork r] && (fork r).WellFormed && (moved r).WellFormed
#guard stating.all fun r => (probs (fork r) 3 5).isEmpty && !(probs (fork r) 5 3).isEmpty
#guard stating.map (fun r => (joined r).carried.any fun c => both c.rel.names) == stating.map fun _ => true
#guard stating.map (fun r => (joined r).facts.any fun f => f.source == .join && both f.stated.names) == stating.map fun _ => true
#guard stating.all fun r => (probs (joined r) 3 5).isEmpty
#guard silent.all fun r => (probs (fork r) 5 3).isEmpty
#guard silent.all fun r => !((joined r).facts.any fun f => f.source == .join && both f.stated.names)
#guard silent.all fun r => !((joined r).carried.any fun c => both c.rel.names)
#guard silent.all fun r => (probs (joined r) 5 3).isEmpty

end CombinedFact

/-! ## TransfersExtend: a counted binder at a formal's referent root

`r^` is the root of the referent of the reference parameter `r`, whose
observations the state protects (`known`), so no name of a well-formed state
reads it. A header whose counted binder has that root makes the binder's
name read it, and the header's state is not well formed. `Act.formedIn`
keeps a declaration and an atomic statement off such a root by
`placementFresh`, and `HeaderInfo.formedIn` now asks it of the binder. -/

namespace BinderAtFormal

def sig : EntrySig cx := sigOf [("lo", u64, false), ("hi", u64, false), ("r", T.ref u64, true)]
def entering : Cx := stateAtEntry cx sig
def loopAt (root : String) : HeaderInfo :=
  { Binder.h with writes := [], counted := Binder.h.counted.map fun b => { b with root } }
def hdr (root : String) : Cx := header cx never entering (loopAt root)

#guard sig.formed && entering.WellFormed
#guard (loopAt "i").formedIn entering [] && (hdr "i").WellFormed
#guard !(hdr "r^").WellFormed
#guard (hdr "r^").names.any (·.2 == "r^") && (hdr "r^").known.any (·.1 == "r^")
#guard !(loopAt "r^").formedIn entering []

end BinderAtFormal

/-! ## TransfersExtend: a join whose fork has an alias of one of its own nodes

The fork's alias of `one`, a node of it, names `zzz`, which no state has. The
join takes `zzz` for the value of `x` at the fork and records a bound of the
joined value over it, a fact that reads no value of the join's state. Each
input is well formed. No node of a well-formed state is an alias, and
`joinFormed` now asks that of the fork. -/

namespace ForkAliasUnread

/-- A comparison of a value with itself by `<`, which no frame meets. -/
def refuted : Rel → Bool
  | .cmp .lt (.name a) (.name b) => a == b
  | _ => false

/-- A theory step that refutes only the bounds `k >= 1` beside a refuted
comparison, and so finds the supremum 0 of any form there. -/
def contraJ : List Rel → Bool
  | .cmp .ge _ (.lit 128 true k) :: fs => fs.any refuted && decide (1 ≤ k)
  | _ => false

def supJ (fs : List Rel) (_ : Term) : Option Int := if fs.any refuted then some 0 else none

def cxJ : StateSetting := cxWith tRowCmp contraJ supJ

def sigJ : EntrySig cxJ :=
  { fn := "f", params := ([("x", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

def clean : State cxJ :=
  (stateAtEntry cxJ sigJ).applyAll [.lit "one" (u 1) u64, .write "x" [] (.value "one") "w"]
def fork : State cxJ := { clean with aliases := [("one", "zzz")] }
def input (name ver : String) : State cxJ :=
  (clean.applyAll [.own name u64, .write "x" [] (.value name) ver]).addFact
    (name ++ " refuted") [] (.rel (.cmp .lt (n name) (n name))) .branch
def inputs : List (State cxJ) := [input "two" "w0", input "three" "w1"]

#guard inputs.all (·.WellFormed) && inputs.all fun s => !basisContradictory cxJ s
#guard clean.WellFormed && !fork.WellFormed
#guard joinFormed "J" clean inputs && (join cxJ "J" clean inputs).WellFormed
#guard !(join cxJ "J" fork inputs).WellFormed
#guard (join cxJ "J" fork inputs).facts.any fun f => f.source == .join && f.stated.names.contains "zzz"
#guard !joinFormed "J" fork inputs

end ForkAliasUnread

/-! ## EntryCovered: a range parameter's invariant read through its binder

REL-3 gives a parameter's referent's type invariant as a requirement. The
entry state requested the reads of the invariant with its binder replaced by
the parameter's referent, `p^.len`, and then added the clause with the binder
mapped to the value `valuesFor` gave that referent. For a range parameter
whose requested reads are all lengths, that value is the capture itself, so
the fact reads the length of the passed range, while `InvariantsAtEntry`
asked the invariant of the content at the referent's root, the whole array.
Here the invariant is `2 <= w.len`, the array holds two elements and the
range passes one: that premise held and the fact did not. The entry state now
adds the clause with its binder replaced by the referent, as a requirement,
and `InvariantsAtEntry` asks that clause in the entry frame: it reads the
passed range's length, so the arrival passing one element is not an entry
arrival, and the one passing both is covered. -/

namespace RangeInvariant

/-- `[u64]` carries the one invariant `long`. -/
def carriesR : T → List String
  | .arr (.int 64 false) => ["long"]
  | _ => []

/-- The probes' relations, with `carriesR`. -/
def relR : RelSetting := { RelProbe.setting with carries := carriesR }

def cxR : StateSetting :=
  { toRelSetting := relR
    truth := T.bool
    rangeCells := some arrayCells
    projectionTy := projectionType
    measurePath := tMeasurePath
    typed := cxTyped
    range := tRange
    rowCmp := tRowCmp
    rowTruth := fun _ => none
    rowFacts := fun _ _ _ => []
    apply := tApply
    measureFacts := fun _ _ _ _ => []
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := tRowWrites
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .le (lit 2) (len (n "w"))))
    theoryContra := fun _ => false
    theorySup := fun _ _ => none
    partSteps := tPartSteps
    partDepth := 1 }

def refTy : T := T.ref (T.arr u64)

def sigR : EntrySig cxR :=
  { fn := "f", params := [("p", refTy, true)], ranges := [("p", .contiguous)],
    ctx := { params := [("p", refTy)] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] } }

def st : State cxR := stateAtEntry cxR sigR

def slot (i : Nat) : Place := ⟨rootOf "xs", [Layout.slots, i]⟩

/-- The arrival passing the elements `es` of the two-element array `xs`. -/
def arrival (es : List Place) : ArrivalAt cxR :=
  { store := storeOf [("xs", .owned (arrV [3, 7])), ("p", .range (pl "xs").run es)],
    entry := storeOf [("xs", .owned (arrV [3, 7])), ("p", .range (pl "xs").run es)],
    history := [rootOf "p"],
    place := fun r => some (pl (if r == "p^" then "xs" else r)), took := fun _ => none }

def witnessR (es : List Place) : SValuation :=
  let a := arrival es
  { base := fun x => if x == "entry p^" then some (projectRange a.store es) else none,
    own := fun x => if x == "&p" then some (.range (pl "xs").run es) else none,
    took := a.took, place := a.place }

def probsR (es : List Place) : List String :=
  (checkCovers cxR st (arrival es) (witnessR es) (fun _ => "")).problems

/-- `InvariantsAtEntry`'s frame: the binder holds what the referent's root holds. -/
def binderHolds (es : List Place) : Bool :=
  let a := arrival es
  match a.store.get? (pl "xs") with
  | some h => decideStated relR
      { entry := a.entry, now := a.store, history := a.history,
        roots := [{ name := "w", root := (pl "xs").root, held := h, ty := T.arr u64 }] }
      (cxR.carriedClause "long").2
  | none => false

#guard (invariantPositions cxR.toRelSetting sigR.ctx).length == 1
#guard st.facts.any (·.id == "entry invariant 0")
/-- The corrected premise: the clause over the referent in the entry frame. -/
def premise (es : List Place) : Bool :=
  decideStated relR (entryFrame cxR sigR (arrival es))
    ((cxR.carriedClause "long").2.substMany [("w", .deref (.name "p"))])

#guard binderHolds [slot 1] && !premise [slot 1]
#guard !((probsR [slot 1]).any (·.startsWith "the root"))
#guard (probsR [slot 1]).any (·.startsWith "the fact")
#guard premise [slot 0, slot 1]
#guard (probsR [slot 0, slot 1]).isEmpty

end RangeInvariant

/-! ## EntryCovered: a passed range longer than its length's type counts

A clause that reads an element of a range parameter makes the entry state
name the range's length, a `u64`, with that type's facts. `EntryArrival`
asked nothing of the number of elements passed. Where it is beyond what the
type counts the length has no value, so its type facts hold under no
valuation: every other premise of an entry arrival held and the state covered
the arrival under none. `StateLaws` leaves the type's range to the setting, so
this one counts to 1 and passes two elements in place of 2^64. An entry
arrival now has the reads of the entry's clauses available, which asks that
the length be a value of its type; one element passed is covered. -/

namespace LongRange

/-- The word type's range is 0 to 1; every other type's is the probes'. -/
def rangeL : T → Option (Int × Int)
  | .int 64 false => some (0, 1)
  | ty => tRange ty

def typedL (w : Owned) (ty : T) : Bool :=
  cxTyped w ty && match w, ty with
    | .int _ _ z, .int 64 false => decide (z ≤ 1)
    | _, _ => true

def cxL : StateSetting := { cx with typed := typedL, range := rangeL }

def refTy : T := T.ref (T.arr u64)

def sigL : EntrySig cxL :=
  { fn := "f", params := [("p", refTy, true)], ranges := [("p", .contiguous)],
    ctx := { params := [("p", refTy)] },
    contract := { params := ["p"], result := "out", ensures := [],
                  requires := [.rel (.cmp .le (.index (.deref (n "p")) (lit 0)) (lit 1))] } }

def st : State cxL := stateAtEntry cxL sigL

def slot (i : Nat) : Place := ⟨rootOf "xs", [Layout.slots, i]⟩

/-- The arrival passing the elements `es` of the two-element array `xs`. -/
def arrival (es : List Place) : ArrivalAt cxL :=
  { store := storeOf [("xs", .owned (arrV [1, 0])), ("p", .range (pl "xs").run es)],
    entry := storeOf [("xs", .owned (arrV [1, 0])), ("p", .range (pl "xs").run es)],
    history := [rootOf "p"],
    place := fun r => some (pl (if r == "p^" then "xs" else r)), took := fun _ => none }

def probs (es : List Place) : List String :=
  let a := arrival es
  (checkCovers cxL st a
    { base := fun x => if x == "entry p^" then some (projectRange a.store es) else none,
      own := fun x => if x == "&p" then some (.range (pl "xs").run es) else none,
      took := a.took, place := a.place } (fun _ => "")).problems

/-- The premises of an entry arrival before the reads were asked for, those
the signature and the store decide. -/
def before (es : List Place) : Bool :=
  let a := arrival es
  let fr := entryFrame cxL sigL a
  sigL.formed && comparedApart cxL sigL a.entry fr.roots &&
    a.store.get? (pl "p") == some (.range (pl "xs").run es) &&
    typedHeld cxL (.range (pl "xs").run es) refTy && cxL.refValid a.history (rootOf "p") &&
    captureTyped cxL (T.arr u64) (some .contiguous) a.entry (pl "xs") (.range (pl "xs").run es) &&
    sigL.contract.requires.all (decideStated cxL.toRelSetting fr)

/-- What the reads' availability asks of the range's length. -/
def counted (es : List Place) : Bool :=
  inTypeRange cxL (.owned (.int 64 false (Int.ofNat es.length))) (cxL.int 64 false)

#guard (invariantPositions cxL.toRelSetting sigL.ctx).isEmpty
#guard before [slot 0, slot 1] && !counted [slot 0, slot 1]
#guard !((probs [slot 0, slot 1]).any (·.startsWith "the root"))
#guard (probs [slot 0, slot 1]).any (·.endsWith "names a value with no content")
#guard before [slot 0] && counted [slot 0]
#guard (probs [slot 0]).isEmpty

end LongRange

/-! ## The entry state: a type invariant near the size limit

The entry state added an invariant's clause over the parameter only where that
clause was formed as a requirement as written. REL-3 gives every type invariant
whatever its size, and `p^` has one node more than the binder it replaces, so an
invariant its type's declaration admits was lost at the entry. The entry state
now adds each. -/

namespace LongInvariant

open ReturnReads.RangeInvariantAtReturn (settingOf long)

def passed : PlaceCtx (settingOf long).toRelSetting := { params := [("p", T.ref (T.arr u64))] }
def sig : EntrySig (settingOf long) := { ReturnReads.RangeInvariantAtReturn.sigI long with ctx := passed }
def arrival : ArrivalAt (settingOf long) := ReturnReads.RangeInvariantAtReturn.a long
def st : State (settingOf long) := stateAtEntry (settingOf long) sig
def overReferent : Stated := long.substMany [("w", .deref (n "p"))]

#guard sig.formed && (statedFailure (settingOf long).toRelSetting passed .requirement overReferent).isSome
#guard decideStated (settingOf long).toRelSetting (entryFrame (settingOf long) sig arrival) overReferent
#guard st.WellFormed && st.facts.any (·.id == "entry invariant 0")
#guard (checkCovers (settingOf long) st arrival (ReturnReads.RangeInvariantAtReturn.v long) (fun _ => "")).problems.isEmpty

end LongInvariant

/-! ## WriteKeepsCovered: a write the state's new version does not follow

Instances in which the state after a write would not cover the arrival after
it without one condition. In each the version at entry is fixed by the entry store and the
written version by the act, so another valuation gives the roots nothing
else. Each pairs the condition, which leaves the instance out or gives its
version the store's content, with the nearest instance that keeps the cover. -/
namespace WriteGaps

/-- The slots of all elements: those the slot map gives below the length. -/
def everySlot (τ : RelSetting) (ty : τ.Ty) (w : Owned) (sel : SRowSelection) (_ : String → Option Int) :
    Option (List Nat) :=
  match sel with
  | .all => do
    let n ← τ.measure ty "len" w
    (List.range n.toNat).mapM fun i => τ.slot ty w (Int.ofNat i)
  | _ => none

/-- The place a write of a root names, and the arrival after it. -/
def written {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (root : String) (place : SPath)
    (x : String) : Option (Place × ArrivalAt σ) := do
  let p ← placeUnder σ st v root place
  let s ← a.store.put p (contentIn (evalAll σ v st) (st.canon x))
  return (p, { a with store := s })

def formed {σ : StateSetting} (st : State σ) (root : String) (place : SPath) (x ver : String) : Bool :=
  (Act.write root place (.value x) ver : Act σ).formedIn st

/-- `ActTaken` of a write of a value, the arrival after it being the one
`written` gives, and `sameBut` by its construction. -/
def taken {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (root : String) (place : SPath)
    (x ver : String) : Bool :=
  formalValid st a root && leadsAlike σ st v a root place && (written st a v root place x).any fun (p, a') =>
    constantsKept σ.toRelSetting a.store a'.store && attributedWrite st a root p true && placeApart st a root p &&
      storeTyped σ (st.perform (.write root place (.value x) ver)) a'

def coveredBy {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  (checkCovers σ st a v (fun _ => "")).problems.isEmpty

/-- Whether the state after the write covers the arrival after it. -/
def coversAfter {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (root : String) (place : SPath)
    (x ver : String) : Bool :=
  (written st a v root place x).any fun (_, a') =>
    coveredBy (st.perform (.write root place (.value x) ver)) a' v

/-! The reference parameter `p` has left the state, which observes its
referent whole. The arrival places `p` where the entry store holds a
reference to `other`, so the check that the write of `x` is apart from the
referent looks at `other`, while `x` lies at the referent. A write is formed
only where the parameters the observations read are roots
(`State.formalsRooted`). -/
namespace Left

def whole : Cx :=
  let st := (stateAtEntry cx (sigOf [("p", T.ref u64, true), ("x", u64, false)])).applyAll [.lit "two" (u 2) u64]
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [] }] }) }
def st : Cx := whole.perform (.leave "p")
def store : Store := storeOf [("p", .ref (pl "obj")), ("obj", o 1), ("q", .ref (pl "other")), ("other", o 5)]
def a (p : String) : ArrivalAt cx :=
  { store, entry := store, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "p^" || r == "x" then "obj" else if r == "p" then p else r)) }
def v (p : String) : SValuation := val (a p) [("entry p^", u 1), ("entry x", u 1)] [("&p", .ref (pl "obj"))]

#guard st.WellFormed && coveredBy st (a "q") (v "q")
#guard taken st (a "q") (v "q") "x" [] "two" "x1" && !coversAfter st (a "q") (v "q") "x" [] "two" "x1"
#guard !formed st "x" [] "two" "x1"
-- With `p` placed where it was at entry, the write is refused, and the state
-- that still has `p` covers no arrival that places it elsewhere.
#guard formed whole "x" [] "two" "x1" && coveredBy whole (a "p") (v "p") && !taken whole (a "p") (v "p") "x" [] "two" "x1"
#guard whole.WellFormed && !coveredBy whole (a "q") (v "q")

end Left

/-! A type with elements has a field `n` whose part is the length word. The
row reads every element and writes `n`. The version and the store differ at
the second element, which the length 1 hides. The write of 2 shows it. The
setting breaks `StateLaws.layout_apart`: the field lies at a word a lookup
reads, and a type with elements has a field. -/
namespace Word

def layout : StateSetting :=
  { IndexSupport.layout with
    toRelSetting := { IndexSupport.layout.toRelSetting with
      field := fun t f => match t, f with
        | .arr _, "n" => some (0, u64)
        | t, f => tField t f }
    rowSlots := everySlot IndexSupport.layout.toRelSetting }
def st : State layout :=
  let st := (entryRoots layout
    { fn := "first", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }).perform (.lit "two" (u 2) u64)
  { st with known := st.known.map fun (r, d) =>
      (r, { d with reads := [{ path := [], selection := .all }], writes := [{ path := [.field "n"] }] }) }
def a (last : Int) : ArrivalAt layout :=
  { store := storeOf [("xs", .owned (projV [1, 3, last])), ("p", .ref (pl "xs"))],
    entry := storeOf [("xs", .owned (projV [1, 3, 7])), ("p", .ref (pl "xs"))],
    history := [rootOf "p"], took := fun _ => none,
    place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v (last : Int) : SValuation :=
  { base := fun _ => some (projV [1, 3, 7]), own := fun _ => none, place := (a last).place, took := (a last).took }

#guard st.WellFormed && coveredBy st (a 9) (v 9)
#guard formed st "p^" [.field "n"] "two" "w1" && taken st (a 9) (v 9) "p^" [.field "n"] "two" "w1"
#guard !coversAfter st (a 9) (v 9) "p^" [.field "n"] "two" "w1"
#guard !layoutApart layout (projV [1, 3, 7]) (T.arr u64) (.field "n") (.field "n") (.slot 0)
-- The fields and the element type apart, the descriptor alone breaks it.
#guard (layoutPaths layout (T.arr u64) (projV [1, 3, 7]) (.slot 0)).any (!pathsApart [0] ·)
-- Where the hidden element is the version's, the write keeps the cover.
#guard taken st (a 7) (v 7) "p^" [.field "n"] "two" "w1" && coversAfter st (a 7) (v 7) "p^" [.field "n"] "two" "w1"

end Word

/-! `StateLaws.layout_apart` on values of the ordinary layouts of `cx`, the
steps two elements, two fields, two payload fields and two projected
elements. Every step is one the value has, but for the payload field of the
variant it does not hold, which has the same part. -/
namespace Layouts

def has (w : Owned) (ty : T) (s : ObservationStep) : Bool := (s.part cx w ty).isSome
def apart (w : Owned) (ty : T) (s t : ObservationStep) : Bool :=
  [LayoutQuery.slot 0, .slot 1, .slot 9, .segment 0, .measure "len", .rowSlots .all, .rowSlots .whole].all fun q =>
    layoutApart cx w ty s t q && layoutApart cx w ty t s q && layoutApart cx w ty s s q

#guard [T.arr u64, T.wordStorage].all fun ty =>
  has (arrV [3, 7]) ty (.index 0) && has (arrV [3, 7]) ty (.index 1) && apart (arrV [3, 7]) ty (.index 0) (.index 1) &&
    !(layoutPaths cx ty (arrV [3, 7]) (.slot 0)).isEmpty
#guard has (pairV 1 2 3) T.pair (.field "lo") && has (pairV 1 2 3) T.pair (.field "hi") &&
  apart (pairV 1 2 3) T.pair (.field "lo") (.field "hi")
#guard has (branch 1 2) T.insn (.payload "Branch" "t") && has (branch 1 2) T.insn (.payload "Branch" "c") &&
  apart (branch 1 2) T.insn (.payload "Branch" "t") (.payload "Branch" "c")
#guard has (jump 1) T.insn (.payload "Jump" "t") && !has (jump 1) T.insn (.payload "Branch" "t") &&
  apart (jump 1) T.insn (.payload "Jump" "t") (.payload "Branch" "t")
#guard has (projV [3, 7]) (T.projection u64) (.index 0) && has (projV [3, 7]) (T.projection u64) (.index 1) &&
  apart (projV [3, 7]) (T.projection u64) (.index 0) (.index 1)

end Layouts

/-! A range that captured the length word as its element, in a function that
declares a write of the length and reads every element. A write through the
range changes the length, which shows the second element as in `Word`. A
step names no measure, so its write is under a declared write of contents
(`attributedWrite`). The setting names the slot `next` for a row's window
part `next`, which `RowWord` uses. -/
namespace Length

def layout (next : Nat) : StateSetting :=
  { IndexSupport.layout with
    rowSlots := fun ty w sel idx =>
      if sel == .window "next" then some [next] else everySlot IndexSupport.layout.toRelSetting ty w sel idx }
def target : RefTarget :=
  { cond := [], root := "p^", ver := entryVerName "p^", path := [], capture := .all }
def st (next : Nat) (declared : SRowSelection) : State (layout next) :=
  let st := (entryRoots (layout next)
    { fn := "first", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }).applyAll
    [.lit "zero" (u 0) u64, .lit "two" (u 2) u64]
  let st := st.addValue "r" (.ref [target]) (T.ref (T.arr u64))
  { st with known := st.known.map fun (r, d) =>
      (r, { d with reads := [{ path := [], selection := .all }], writes := [{ path := [], selection := declared }] }) }
def captured : Held := .range (pl "xs").run [(pl "xs").below [0]]
def a (next : Nat) (last : Int) : ArrivalAt (layout next) :=
  { store := storeOf [("xs", .owned (projV [1, 3, last])), ("p", .ref (pl "xs")), ("r", captured)],
    entry := storeOf [("xs", .owned (projV [1, 3, 7])), ("p", .ref (pl "xs"))],
    history := [rootOf "p", rootOf "r"], took := fun _ => none,
    place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v (last : Int) : SValuation :=
  { base := fun _ => some (projV [1, 3, 7]), own := fun x => if x == "r" then some captured else none,
    place := (a 2 last).place, took := (a 2 last).took }
def act (next : Nat) : Act (layout next) := .through "r" [.index "zero"] (.value "two") "w"
/-- The premises of `ActTaken` for the write, `step` as `attributedWrite`
takes it. -/
def taken (next : Nat) (declared : SRowSelection) (last : Int) (step : Bool) : Bool :=
  let (st, a, v) := (st next declared, a next last, v last)
  (act next).formedIn st && target.selected v (evalAll (layout next) v st) && referenceValid st a v "r" &&
    (throughPlace (layout next) st v a.store "r" target [.index "zero"]).any fun p =>
      (a.store.put p (some (o 2))).any fun s =>
        let a' := { a with store := s }
        constantsKept (layout next).toRelSetting a.store a'.store && attributedWrite st a "p^" p step &&
          placeApart st a "p^" p && storeTyped (layout next) (st.perform (act next)) a'
def after (next : Nat) (last : Int) : ArrivalAt (layout next) :=
  { a next last with
    store := (a next last).store.setRoot (rootOf "xs") (some (.owned (projV [2, 3, last]))) }
/-- Whether the state covers the arrival, before the write and after it. -/
def covered (next : Nat) (declared : SRowSelection) (last : Int) : Bool × Bool :=
  (coveredBy (st next declared) (a next last) (v last),
    coveredBy ((st next declared).perform (act next)) (after next last) (v last))

#guard (st 2 (.measure "len")).WellFormed
#guard (st 2 (.measure "len")).targetsOf (st 2 (.measure "len")).nodes.length "r" == [target]
#guard taken 2 (.measure "len") 9 false && covered 2 (.measure "len") 9 == (true, false)
#guard !taken 2 (.measure "len") 9 true
-- Where the hidden element is the version's, the state covers the arrival.
#guard covered 2 (.measure "len") 7 == (true, true)

end Length

/-! The function of `Length` declares a write of the window part `next`, which
no subscript selects. Where that slot is the length word, a step's write of
it shows the second element. `StateLaws.slots_apart` excludes the setting:
`layout_apart` speaks of the steps an observation takes, not of a slot a row
names. -/
namespace RowWord

def slotsGood (next : Nat) : Bool :=
  [LayoutQuery.slot 0, .slot 9, .measure "len", .rowSlots .all, .rowSlots (.window "next")].all fun q =>
    [SRowSelection.all, .window "next"].all fun sel =>
      slotsApart (Length.layout next) (projV [1, 3, 7]) (T.arr u64) sel (fun _ => none) q

#guard Length.taken 0 (.window "next") 9 true && Length.covered 0 (.window "next") 9 == (true, false)
#guard Length.covered 0 (.window "next") 7 == (true, true)
#guard !slotsGood 0
-- With `next` the slot past the last element, the setting has the law and the
-- declared write gives the write of the length no authority.
#guard slotsGood 2 && !Length.taken 2 (.window "next") 9 true
#guard [LayoutQuery.slot 0, .segment 1, .measure "len", .rowSlots .all].all fun q =>
  [(RowStorage.window, SRowSelection.window "next"), (RowStorage.ring, .window "next"), (RowStorage.segments, .all)].all
    fun (w, sel) => slotsApart RowStorage.env w T.wordStorage sel (fun _ => none) q

end RowWord

/-! A captured range whose second element lies within its first. The version
holds the two apart, so a write of the second changes one slot of it and both
elements of the store. No state covers an arrival with such a capture, whose
elements must lie apart (`captureTyped`). -/
namespace Nested

/-- A tree of aggregates, at most `k` deep. -/
def tree : Nat → Owned → Bool
  | k + 1, .agg _ _ ps => ps.toList.all fun p => p.all (tree k)
  | _, _ => false

def isPair : T → Bool
  | .pair => true
  | _ => false

/-- `pair` is here the type of the trees, whose elements are its parts. -/
def nest : StateSetting :=
  { cx with
    toRelSetting := { cx.toRelSetting with
      field := fun t f => if isPair t then none else tField t f
      element := fun t => if isPair t then some T.pair else tElement t
      slotsPath := fun t => if isPair t then [] else tSlotsPath t
      slot := fun t w z => if isPair t then (if 0 ≤ z ∧ z.toNat < w.partCount then some z.toNat else none)
        else tSlot t w z }
    typed := fun w t => if isPair t then tree 4 w else cxTyped w t
    rowSlots := fun _ w sel _ => if sel == .all then some (List.range w.partCount) else none }

def leaf (tag : Nat) : Owned := .agg false tag .nil
def node (ps : List Owned) : Owned := .agg false 0 (Parts.ofList (ps.map some))
def st : State nest :=
  let st := (entryRoots nest
    { fn := "f", params := [("p", T.ref T.pair, true)], ctx := { params := [("p", T.ref T.pair)] },
      ranges := [("p", .contiguous)],
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }).applyAll
    [.lit "one" (u 1) u64, .lit "new" (leaf 1) T.pair]
  let rows : List RowRegion := [{ path := [], selection := .all }]
  { st with known := st.known.map fun (r, d) => (r, { d with reads := rows, writes := rows }) }
def xs (second : Path) : Held := .range (pl "xs").run [(pl "xs").below [0], (pl "xs").below second]
def a (second : Path) : ArrivalAt nest :=
  let s := storeOf [("xs", .owned (node [node [leaf 0], leaf 0])), ("p", xs second)]
  { store := s, entry := s, history := [rootOf "p"], took := fun _ => none,
    place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v (second : Path) : SValuation :=
  { base := fun _ => some (node [node [leaf 0], leaf 0]), own := fun _ => some (xs second),
    place := (a second).place, took := (a second).took }

#guard st.WellFormed && !coveredBy st (a [0, 0]) (v [0, 0])
#guard formed st "p^" [.index "one"] "new" "w1" && taken st (a [0, 0]) (v [0, 0]) "p^" [.index "one"] "new" "w1"
#guard !coversAfter st (a [0, 0]) (v [0, 0]) "p^" [.index "one"] "new" "w1"
-- With the second element beside the first, the write keeps the cover.
#guard coveredBy st (a [1]) (v [1]) && taken st (a [1]) (v [1]) "p^" [.index "one"] "new" "w1"
#guard coversAfter st (a [1]) (v [1]) "p^" [.index "one"] "new" "w1"

end Nested

/-! A write through a range of a value that has no content at the arrival,
as a value of a branch the arrival did not take has none. The write leaves
its place with no value in the store, and so does the version. -/
namespace Absent
open Nested

def st : State nest := Nested.st.addValue "gone" .own T.pair
def v : SValuation := { Nested.v [1] with own := fun x => if x == "gone" then none else some (xs [1]) }

#guard formed st "p^" [.index "one"] "gone" "w1" && coveredBy st (a [1]) v
#guard (contentIn (evalAll nest v st) "gone").isNone && taken st (a [1]) v "p^" [.index "one"] "gone" "w1"
#guard coversAfter st (a [1]) v "p^" [.index "one"] "gone" "w1"

end Absent

/-! The version of a referent has only the length word, and the store has a
vacant element beside it, which no observation tells apart. A write through a
range fills the element in the store, and the version has no part to fill.
The path of a range write must name a part the version has
(`RangeSource.address`), as a walked path must. -/
namespace Vacant

def layout : StateSetting := Length.layout 2
def st : State layout :=
  let st := ((Length.st 2 (.measure "len")).addNode "p1" (.ver .base) (T.arr u64)).setRoot "p^" "p1"
  let rows : List RowRegion := [{ path := [], selection := .all }]
  { st with known := st.known.map fun (r, d) => (r, { d with reads := rows, writes := rows }) }
def captured : Held := .range (pl "xs").run [(pl "xs").below [1]]
def vacant : Owned := .agg false 0 (.full (u 1) (.vacant .nil))
def a : ArrivalAt layout :=
  { Length.a 2 7 with store := storeOf [("xs", .owned vacant), ("p", .ref (pl "xs")), ("r", captured)] }
def v (version : Owned) : SValuation :=
  { Length.v 7 with
    base := fun x => some (if x == "p1" then version else projV [1, 3, 7])
    own := fun x => if x == "r" then some captured else none }
def place (version : Owned) : Option Place :=
  throughPlace layout st (v version) a.store "r" Length.target [.index "zero"]
def after : ArrivalAt layout :=
  { a with store := a.store.setRoot (rootOf "xs") (some (.owned (projV [1, 2]))) }

#guard (Length.act 2).formedIn st && referenceValid st a (v vacant) "r" && attributedWrite st a "p^" ((pl "xs").below [1]) true
#guard st.WellFormed && coveredBy st a (v (projV [1])) && coveredBy st a (v vacant)
#guard !coveredBy (st.perform (Length.act 2)) after (v (projV [1]))
#guard (place (projV [1])).isNone
-- Where the version has the vacant element, the write fills it there too.
#guard place vacant == some ((pl "xs").below [1])
#guard coveredBy (st.perform (Length.act 2)) after (v vacant)

end Vacant

/-! A map takes no value but an `Option` at an entry, while a part of an
aggregate takes any. A version whose written path ended at an entry could
refuse a content the store's part took, so no place a path names lies directly
in a map (`Owned.partAt`). -/
namespace Entry

def map : Owned := .keyed (.nil false)

#guard (map.setAt [0] none).isSome && (map.setAt [0] (some (.agg false 1 (Parts.ofList [some (u 1)])))).isSome
#guard (map.setAt [0] (some (u 1))).isNone && !map.partAt [0]
#guard (Vacant.vacant.setAt [1] (some (u 1))).isSome && Vacant.vacant.partAt [1]

end Entry

end WriteGaps

/-! ## CallWritesCovered: the writes of a call against the store it returns

The state after a call's writes covers the arrival after the return where
the premises of the return hold (`returned`). Each section has calls that
meet one of the premises or one choice of the versions, with a call beside
it that lacks the premise and whose returned store no input of the versions
covers. -/
namespace CallWriteGaps

/-- One entry of the row of a call that writes the places `written`: it has one
selected target, its places resolve before the call, and each is attributed,
apart from what the other roots read before the call and, where `later` says
so, after it, and below kept ancestors. -/
def entryReturned {σ : StateSetting} (st : State σ) (v : SValuation) (a a' : ArrivalAt σ) (later : Bool)
    (written : List (String × Place)) (w : String × RowRegion) : Bool :=
  match (st.targetsOf st.nodes.length w.1).filter (RefTarget.selected v (evalAll σ v st)) with
  | [t] => (rowPlaces σ st v a.store w.1 t w.2).any fun qs => qs.all fun q =>
      attributedWrite st a t.root q && placeApart st a t.root q (atCall := true) &&
        (!later || placeApart st a' t.root q (atCall := true)) && ancestorsKept written a.store a'.store (t.root, q)
  | _ => false

/-- The premises of `CallReturned` for a call with no clauses, but for the
argument comparison and the frame, which holds as the stores of each
instance differ only below the written places. Without `later`, the written
places are not asked to be apart from what the other roots read after the
call. -/
def returned {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) (a a' : ArrivalAt σ)
    (later : Bool := true) : Bool :=
  info.formedIn st && st.WellFormed && WriteGaps.coveredBy st a v &&
    (callWrites σ info st.canon).all (entryReturned st v a a' later (callPlaces σ st info v a.store)) &&
    shownAlike σ st v a a' (callPlaces σ st info v a.store) && lookupsKept st a a' (callPlaces σ st info v a.store) &&
    info.returnClauses.isEmpty && storeTyped σ st a' && constantsKept σ.toRelSetting a.entry a.store

/-- The places of a call's row, in its order. -/
def placesOf {σ : StateSetting} (st : State σ) (info : CallInfo σ) (v : SValuation) (a : ArrivalAt σ) :
    List (Option (List Place)) :=
  (callWrites σ info st.canon).map fun w =>
    (st.singleTarget w.1).bind fun t => rowPlaces σ st v a.store w.1 t w.2

/-- The word layout of `IndexSupport`, whose word 0 is the length, with the
slots of all elements and of the window parts `last` and `filled` [WIN-2]. A
call that runs a body reads its row's `last` as `filled`. -/
def layout (rows : List (String × RowRegion)) : StateSetting :=
  { IndexSupport.layout with
    rowWrites := fun _ => rows
    rowSlots := fun ty w sel idx => if sel == .window "last" then
        (IndexSupport.lengthWord w).bind fun n => if 0 < n then some [n.toNat] else none
      else if sel == .window "filled" then (IndexSupport.lengthWord w).map fun n => (List.range n.toNat).map (· + 1)
      else WriteGaps.everySlot IndexSupport.layout.toRelSetting ty w sel idx }

def arrival {rows : List (String × RowRegion)} (w : Owned) : ArrivalAt (layout rows) :=
  let s := storeOf [("xs", .owned w)]
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none, place := fun r => some (pl r) }

def after {rows : List (String × RowRegion)} (old post : Owned) : ArrivalAt (layout rows) :=
  { arrival (rows := rows) old with store := storeOf [("xs", .owned post)] }

def values : SValuation :=
  { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun r => some (pl r) }

def caller (rows : List (String × RowRegion)) (old : Owned) (ty : T) (i j : Int) : State (layout rows) :=
  ({} : State (layout rows)).applyAll
    [.lit "array" old ty, .declare "xs" "xs" "array" "xs0", .form "ptr" "xs" [] (T.ref ty) none,
     .lit "vi" (u i) u64, .lit "vj" (u j) u64]

def info (rows : List (String × RowRegion)) (ty : T) : CallInfo (layout rows) :=
  { callee := "update", values := [("i", "vi"), ("j", "vj")], refs := [("p", "ptr")],
    ctx := { params := [("p", T.ref ty), ("i", u64), ("j", u64)] },
    contract := { params := ["p", "i", "j"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }

def params {rows : List (String × RowRegion)} (ty : T) (i j : Int) : List (RootEntry (layout rows).toRelSetting) :=
  [{ name := "p", root := rootOf "p", held := .ref (pl "xs"), ty := T.ref ty },
   { name := "i", root := rootOf "i", held := o i, ty := u64 },
   { name := "j", root := rootOf "j", held := o j, ty := u64 }]

/-! `last` and an element of an element, the first containing the second.
EFF-5 does not compare them: an index and a window's last part overlap
whatever the values. The call shortens the inner array and changes its
element 1, which is past the new length. Each entry selects its places in the
version before the call, so the order of the entries does not matter. -/
namespace Within

def last : String × RowRegion := ("p", { path := [], selection := .window "last" })
def inner : String × RowRegion := ("p", { path := [.index "i", .index "j"] })
def ty : T := T.arr (T.arr u64)
def outer (xs : List Int) : Owned := .agg false 0 (Parts.ofList [some (u 1), some (projV xs)])
def old : Owned := outer [2, 3, 7]
def post : Owned := outer [1, 3, 9]
def st (rows : List (String × RowRegion)) := caller rows old ty 0 1
def premises (rows : List (String × RowRegion)) : Bool :=
  returned (st rows) (info rows ty) values (arrival old) (after old post) &&
    callCompared (layout rows) (st rows) (info rows ty) values (arrival (rows := rows) old).store (params ty 0 1)
def covers (rows : List (String × RowRegion)) (inputs : List (String × Option Held)) : Bool :=
  WriteGaps.coveredBy (callWritten (layout rows) (st rows) (info rows ty)) (after old post) (values.supply inputs)

#guard premises [last, inner] && premises [inner, last]
#guard placesOf (st [last, inner]) (info [last, inner] ty) values (arrival old) ==
  [some [(pl "xs").below [1]], some [(pl "xs").below [1, 2]]]
#guard covers [last, inner] [("call write 0#0", some (.owned post)), ("call write 1#0", some (.owned post))]
#guard covers [inner, last] [("call write 0#0", some (.owned post)), ("call write 1#0", some (.owned post))]
#guard !covers [inner, last] [("call write 0#0", some (.owned post)), ("call write 1#0", some (.owned old))]

-- A row that writes an element and the length inside an element. At one index
-- the first contains the second, and the comparison refuses the two: only the
-- words a lookup reads are left out of it, not a length an entry declares.
def two : Owned := .agg false 0 (Parts.ofList [some (u 2), some (projV [2, 3, 7]), some (projV [2, 3, 7])])
def nested (i j : Int) : Bool :=
  let rows : List (String × RowRegion) :=
    [("p", { path := [.index "i"] }), ("p", { path := [.index "j"], selection := .measure "len" })]
  callCompared (layout rows) (caller rows two ty i j) (info rows ty) values (arrival (rows := rows) two).store
    (params ty i j)

#guard nested 0 1 && nested 1 0 && !nested 0 0 && !nested 1 1

end Within

/-! The length word and an element. The new length hides the element the row
also writes. The lookup of the element reads the length word, which the other
entry writes. One argument supplies both, and WIN-2 lets a measure overlap no
slot, so the argument comparison admits the two in either order. -/
namespace Length

def len : String × RowRegion := ("p", { path := [], selection := .measure "len" })
def elem : String × RowRegion := ("p", { path := [.index "i"] })
def last : String × RowRegion := ("p", { path := [], selection := .window "last" })
def ty : T := T.arr u64
def old : Owned := projV [2, 3, 7]
def post : Owned := projV [1, 3, 9]
def st (rows : List (String × RowRegion)) := caller rows old ty 1 0
def premises (rows : List (String × RowRegion)) : Bool :=
  returned (st rows) (info rows ty) values (arrival old) (after old post)
def compared (rows : List (String × RowRegion)) : Bool :=
  callCompared (layout rows) (st rows) (info rows ty) values (arrival (rows := rows) old).store (params ty 1 0)
def covers (rows : List (String × RowRegion)) (inputs : List (String × Option Held)) : Bool :=
  WriteGaps.coveredBy (callWritten (layout rows) (st rows) (info rows ty)) (after old post) (values.supply inputs)

#guard premises [len, elem] && premises [elem, len]
#guard covers [len, elem] [("call write 0#0", some (.owned post)), ("call write 1#0", some (.owned post))]
#guard covers [elem, len] [("call write 0#0", some (.owned post)), ("call write 1#0", some (.owned post))]
#guard compared [len, elem] && compared [elem, len] && compared [elem] && compared [len]
-- Two arguments that name one window. EFF-5 refuses a write of an element
-- through the one and a read of the element at the same index through the
-- other, and a write of the length and a read of it.
def two (w r : RowRegion) : Bool :=
  let env : StateSetting := { layout [("p", w)] with rowPaths := fun _ x => if x == "q" then [r] else [] }
  let ref := T.ref ty
  comparedApart env
    { fn := "update", params := [("p", ref, true), ("q", ref, true), ("i", u64, false)],
      ctx := { params := [("p", ref), ("q", ref), ("i", u64)] },
      contract := { params := ["p", "q", "i"], result := "out", requires := [], ensures := [] } }
    (arrival (rows := []) old).store
    [{ name := "p", root := rootOf "p", held := .ref (pl "xs"), ty := ref },
     { name := "q", root := rootOf "q", held := .ref (pl "xs"), ty := ref },
     { name := "i", root := rootOf "i", held := o 1, ty := u64 }]

#guard !two elem.2 elem.2 && !two len.2 len.2
-- A write of the length and a use of the window's last slot. The lookup of the
-- slot reads the length, and a measure overlaps no slot [WIN-2].
#guard two len.2 last.2
-- A row of the parts the prelude's `take_back` declares, in a function that
-- runs a body.
#guard premises [last, len] && compared [last, len] && compared [last]

end Length

/-! A reference parameter `p` has left the state, which observes its referent
whole. The call writes `x` through a reference, and the apartness of that
write from the referent is judged at the place the arrival gives `p`, as in
`WriteGaps.Left`. The call is not formed in that state. -/
namespace Left
open WriteGaps.Left (whole v)

def st (left : Bool) : Cx :=
  let s := whole.perform (.form "ptr" "x" [] (T.ref u64) none)
  if left then s.perform (.leave "p") else s
def info : CallInfo cx :=
  { callee := "setSecond", values := [], refs := [("q", "ptr")], ctx := { params := [("q", T.ref u64)] },
    contract := { params := ["q"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def a (p : String) : ArrivalAt cx := WriteGaps.Left.a p
def a' (p : String) : ArrivalAt cx := { a p with store := (a p).store.setRoot (rootOf "obj") (some (o 2)) }
def compared (left : Bool) (p : String) : Bool :=
  callCompared cx (st left) info (v p) (a p).store [entryOf "q" (T.ref u64) (.ref (pl "obj"))]
def covers (left : Bool) (p : String) : Bool :=
  WriteGaps.coveredBy (callWritten cx (st left) info) (a' p) ((v p).supply [("call write 0#0", some (o 2))])

#guard !info.formedIn (st true) && !covers true "q" && !(st true).formalsRooted
-- With `p` in the state and placed where it was at entry, the write is not
-- apart from its referent.
#guard info.formedIn (st false) && !returned (st false) info (v "p") (a "p") (a' "p") && (st false).formalsRooted

end Left

/-! The version of the referent has the length word alone, and the store has
a vacant element beside it, as in `WriteGaps.Vacant`. A row entry over the
elements fills it in the store. `rowPlaces` gives the entry no places where
the version has no part to fill. -/
namespace Vacant
open WriteGaps.Vacant (vacant)

def rows : List (String × RowRegion) := [("p", { path := [], selection := .all })]
def env : StateSetting := layout rows
def st : State env :=
  let st := (entryRoots env
    { fn := "first", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } })
  (st.addNode "p1" (.ver .base) (T.arr u64)).setRoot "p^" "p1"
def info : CallInfo env :=
  { callee := "first", values := [], refs := [("p", "&p")], ctx := { params := [("p", T.ref (T.arr u64))] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def a : ArrivalAt env :=
  { store := storeOf [("xs", .owned vacant), ("p", .ref (pl "xs"))],
    entry := storeOf [("xs", .owned (projV [1, 3, 7])), ("p", .ref (pl "xs"))],
    history := [rootOf "p"], took := fun _ => none, place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v (version : Owned) : SValuation :=
  { base := fun x => some (if x == "p1" then version else projV [1, 3, 7]), own := fun _ => none,
    place := a.place, took := a.took }
def a' : ArrivalAt env := { a with store := a.store.setRoot (rootOf "xs") (some (.owned (projV [1, 2]))) }
def compared (version : Owned) : Bool :=
  callCompared env st info (v version) a.store
    [{ name := "p", root := rootOf "p", held := .ref (pl "xs"), ty := T.ref (T.arr u64) }]
def covers (version : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten env st info) a' ((v version).supply [("call write 0#0", some (.owned (projV [1, 2])))])

#guard !returned st info (v (projV [1])) a a' && !covers (projV [1])
#guard returned st info (v vacant) a a' && covers vacant

end Vacant

/-! The call grows the length word of a referent observed at every element.
The version and the store differ at the second element, which the length 1
hides, as in `WriteGaps.Length`, and the row does not write that element.
A step of the function's own writes no measure, but a call's row may.
`shownAlike` refuses the return that brings the element into view. -/
namespace Shown

def rows : List (String × RowRegion) := [("p", { path := [], selection := .measure "len" })]
def env : StateSetting := layout rows
def info : CallInfo env :=
  { callee := "first", values := [], refs := [("p", "&p")], ctx := { params := [("p", T.ref (T.arr u64))] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def st : State env :=
  let st := entryRoots env
    { fn := "first", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [], selection := .all }] }) }
def a (len last : Int) : ArrivalAt env :=
  { store := storeOf [("xs", .owned (projV [len, 3, last])), ("p", .ref (pl "xs"))],
    entry := storeOf [("xs", .owned (projV [1, 3, 7])), ("p", .ref (pl "xs"))],
    history := [rootOf "p"], took := fun _ => none, place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v : SValuation :=
  { base := fun _ => some (projV [1, 3, 7]), own := fun _ => none, place := (a 1 7).place, took := (a 1 7).took }
def premises (last : Int) : Bool :=
  returned st info v (a 1 last) (a 2 last) &&
    callCompared env st info v (a 1 last).store
      [{ name := "p", root := rootOf "p", held := .ref (pl "xs"), ty := T.ref (T.arr u64) }]
def covers (last : Int) : Bool :=
  WriteGaps.coveredBy (callWritten env st info) (a 2 last)
    (v.supply [("call write 0#0", some (.owned (projV [2, 3, last])))])

#guard !premises 9 && !covers 9
#guard premises 7 && covers 7

end Shown

/-! The call writes the length through `p` and the referent of `q`, a slot of
the same array past the old length. Where the new length shows that slot, the
version of `p`'s referent keeps the slot's old value, and the store has the
one written through `q`. The slot was alike in the version and the store
before the call, so `shownAlike` holds, and it is apart from what `p` observed
before the call. Only the apartness from what `p` observes after the call
fails. -/
namespace Revealed

def rows : List (String × RowRegion) := [("p", { path := [], selection := .measure "len" }), ("q", { path := [] })]
def env : StateSetting := layout rows
def refs : List (String × T) := [("p", T.ref (T.arr u64)), ("q", T.ref u64)]
def info : CallInfo env :=
  { callee := "first", values := [], refs := [("p", "&p"), ("q", "&q")], ctx := { params := refs },
    contract := { params := ["p", "q"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def st : State env :=
  let st := entryRoots env
    { fn := "first", params := refs.map fun (x, ty) => (x, ty, true), ctx := { params := refs },
      contract := { params := ["p", "q"], result := "out", ensures := [], requires := [] } }
  { st with known := st.known.map fun (r, d) =>
      (r, if d.parameter == "p" then { d with reads := [{ path := [], selection := .all }] } else d) }
def old : Owned := projV [1, 3, 7, 8]
/-- The array after the call, with 9 written at the slot `k`. -/
def post (k : Nat) : Owned := projV (([2, 3, 7, 8] : List Int).set k 9)
/-- An arrival at which `q` names the slot `k`. -/
def a (k : Nat) (w : Owned) : ArrivalAt env :=
  { store := storeOf [("xs", .owned w), ("p", .ref (pl "xs")), ("q", .ref ((pl "xs").below [k]))],
    entry := storeOf [("xs", .owned old), ("p", .ref (pl "xs")), ("q", .ref ((pl "xs").below [k]))],
    history := [rootOf "p", rootOf "q"], took := fun _ => none,
    place := fun x => some (if x == "p^" then pl "xs" else if x == "q^" then (pl "xs").below [k] else pl x) }
def v (k : Nat) : SValuation :=
  { base := fun x => if x == entryVerName "q^" then old.at? [k] else some old, own := fun _ => none,
    place := (a k old).place, took := (a k old).took }
def compared (k : Nat) : Bool :=
  callCompared env st info (v k) (a k old).store
    [{ name := "p", root := rootOf "p", held := .ref (pl "xs"), ty := T.ref (T.arr u64) },
     { name := "q", root := rootOf "q", held := .ref ((pl "xs").below [k]), ty := T.ref u64 }]
def covers (k : Nat) : Bool :=
  WriteGaps.coveredBy (callWritten env st info) (a k (post k))
    ((v k).supply [("call write 0#0", some (.owned (post k))), ("call write 1#0", some (o 9))])

#guard compared 2 && returned st info (v 2) (a 2 old) (a 2 (post 2)) (later := false)
#guard !returned st info (v 2) (a 2 old) (a 2 (post 2)) && !covers 2
-- The slot 3 stays past the new length.
#guard compared 3 && returned st info (v 3) (a 3 old) (a 3 (post 3)) && covers 3

end Revealed

/-! `SymRun.continuation` asks for the premises of a return under every
valuation the run admits. A loop's header gives a referent the loop writes a
version with an input of its own, and the cover asks nothing of the parts
that no observation reads: a hidden element, or how many parts there are. A
call that follows can show them. `FromHeader` gives each version what the
store holds of its root (`HeaderInfo.rootValues`), so it admits only the
valuation under which the call after the loop is covered. -/
namespace AfterHeader

def loop : HeaderInfo := { name := "H", writes := [("p^", { path := [.index "k"] })] }
def after {σ : StateSetting} (st : State σ) : State σ := header σ (fun _ _ => false) st loop
def content (v : SValuation) (w : Owned) : SValuation := v.supply [("H p^", some (.owned w))]

def held {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (w : SValuation) : Bool :=
  (loop.rootValues st a).all fun x => decide (ownedOf (w.own x.1) = ownedOf x.2)

/-- What the cover and `FromHeader`, but for `held`, ask of a valuation at the
entering edge. -/
def agreeing {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v w : SValuation) : Bool :=
  loop.formedIn st [] && WriteGaps.coveredBy st a v && WriteGaps.coveredBy (after st) a w &&
    summaryAgreement σ st loop w a &&
    st.nodes.all fun n => sameHeld (contentIn (evalAll σ v st) n.name) (contentIn (evalAll σ w st) n.name)
def admitted {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v w : SValuation) : Bool :=
  agreeing st a v w && (loop.rootValues st a).length == 1 && held st a w

/-- The header's edge admits no valuation that `held` refuses. -/
theorem not_from {σ : StateSetting} {entering input : State σ} {a : ArrivalAt σ} {out : SValuation → Prop}
    {w : SValuation} (h : held entering a w = false) : ¬ FromHeader entering input loop a out w := by
  rintro ⟨_, _, _, _, _, owns⟩
  have h' : held entering a w = true :=
    List.all_eq_true.2 fun x hx => decide_eq_true (by rw [owns x hx])
  rw [h] at h'
  cases h'

/-! The call of `Shown`, after the loop. -/
def shown (w : Owned) : SValuation := content Shown.v w
def shownCovers (w : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten Shown.env (after Shown.st) Shown.info) (Shown.a 2 7)
    ((shown w).supply [("call write 0#0", some (.owned (projV [2, 3, 7])))])

#guard admitted Shown.st (Shown.a 1 7) Shown.v (shown (projV [1, 3, 7])) &&
  returned (after Shown.st) Shown.info (shown (projV [1, 3, 7])) (Shown.a 1 7) (Shown.a 2 7) &&
  shownCovers (projV [1, 3, 7])
#guard [[1, 3, 9], [1, 3]].all fun w =>
  agreeing Shown.st (Shown.a 1 7) Shown.v (shown (projV w)) && !admitted Shown.st (Shown.a 1 7) Shown.v (shown (projV w)) && !shownCovers (projV w)

/-! The call of `Vacant`, after the loop. -/
def vacant : Owned := WriteGaps.Vacant.vacant
def filled (w : Owned) : SValuation := content (Vacant.v vacant) w
def filledCovers (w : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten Vacant.env (after Vacant.st) Vacant.info) Vacant.a'
    ((filled w).supply [("call write 0#0", some (.owned (projV [1, 2])))])

#guard admitted Vacant.st Vacant.a (Vacant.v vacant) (filled vacant) &&
  returned (after Vacant.st) Vacant.info (filled vacant) Vacant.a Vacant.a' && filledCovers vacant
#guard agreeing Vacant.st Vacant.a (Vacant.v vacant) (filled (projV [1])) &&
  !admitted Vacant.st Vacant.a (Vacant.v vacant) (filled (projV [1])) && !filledCovers (projV [1])

end AfterHeader

/-! A call that removes the last element, then one that grows the length
again. The version of the first call takes the removed element from an input
of its own, and nothing observes the element until the second call shows it.
`FromCall` gives the version what the store holds of the root after the first
call (`CallInputs`), and admits no other input. -/
namespace AfterCall

def env : StateSetting :=
  { layout [] with rowWrites := fun f => if f == "hide" then [Length.last, Length.len] else [Length.len] }
def info (callee result : String) : CallInfo env :=
  { callee, values := [], refs := [("p", "&p")], ctx := { params := [("p", T.ref (T.arr u64))] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] },
    result, resultTy := u64, site := callee }
def st : State env :=
  let st := entryRoots env
    { fn := "hide", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [], selection := .all }] }) }
def a (len : Int) : ArrivalAt env :=
  { store := storeOf [("xs", .owned (projV [len, 3, 7])), ("p", .ref (pl "xs"))],
    entry := storeOf [("xs", .owned (projV [2, 3, 7])), ("p", .ref (pl "xs"))],
    history := [rootOf "p"], took := fun _ => none, place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v : SValuation :=
  { base := fun _ => some (projV [2, 3, 7]), own := fun _ => none, place := (a 2).place, took := (a 2).took }
def hidden : State env := callContinuation env st (info "hide" "gone")
def w (input : Owned) : SValuation :=
  v.supply [("hide write 0#0", some (.owned input)), ("hide write 1#0", some (.owned input)), ("gone", some (o 0))]
def covers (input : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten env hidden (info "show" "ret")) (a 2)
    ((w input).supply [("show write 0#0", some (.owned (projV [2, 3, 7])))])

def held {σ : StateSetting} (st : State σ) (info : CallInfo σ) (a' : ArrivalAt σ) (w : SValuation) : Bool :=
  (callWritten σ st info).nodes.all fun n => st.has n.name || match n.kind with
    | .ver (.region _ _ src _) => decide (ownedOf (w.own n.name) = ownedOf (rootContent st a' src.root))
    | _ => true

/-- The return of a call admits no valuation that `held` refuses. -/
theorem not_from {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {r : Held}
    {prior : SValuation → Prop} {w : SValuation} (h : held st info a' w = false) :
    ¬ FromCall st info a a' r prior w := by
  rintro ⟨_, _, owns⟩
  have h' : held st info a' w = true := by
    refine List.all_eq_true.2 fun n hn => ?_
    cases hs : st.has n.name with
    | true => rfl
    | false =>
      rw [Bool.false_or]
      split
      · rename_i old before src row hk
        exact decide_eq_true (by rw [owns n hn hs old before src row hk])
      · rfl
  rw [h] at h'
  cases h'

#guard returned st (info "hide" "gone") v (a 2) (a 1)
#guard [[1, 3, 7], [1, 3, 9]].all fun xs => WriteGaps.coveredBy hidden (a 1) (w (projV xs))
#guard held st (info "hide" "gone") (a 1) (w (projV [1, 3, 7])) &&
  returned hidden (info "show" "ret") (w (projV [1, 3, 7])) (a 1) (a 2) && covers (projV [1, 3, 7])
#guard !held st (info "hide" "gone") (a 1) (w (projV [1, 3, 9])) && !covers (projV [1, 3, 9])

end AfterCall

/-! A call of the prelude's `place_back`, an operation table row, whose `next`
is the one slot, in a function that observes that slot itself. The function's
own row declares `next`, which covers every free slot of a call it makes. The call fills the slot after the last element and grows the
length, so the next slot is another one after it, vacant in the version and
in the store. Where the version has a value there, the return is refused. -/
namespace Appended

def rows : List (String × RowRegion) :=
  [("p", { path := [], selection := .window "next" }), ("p", { path := [], selection := .measure "len" })]
def env : StateSetting :=
  { layout rows with
    rowOp := fun f => if f == "append" then some "place_back" else none
    rowSlots := fun ty w sel idx => if sel == .window "next" then
        (IndexSupport.lengthWord w).map fun n => [n.toNat + 1]
      else if sel == .window "free" then
        (IndexSupport.lengthWord w).map fun n => w.partNumbers.filter (n.toNat < ·)
      else (layout rows).rowSlots ty w sel idx }
def info : CallInfo env :=
  { callee := "append", values := [], refs := [("p", "&p")], ctx := { params := [("p", T.ref (T.arr u64))] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def st : State env := entryRoots env
  { fn := "append", params := [("p", T.ref (T.arr u64), true)], ctx := { params := [("p", T.ref (T.arr u64))] },
    contract := { params := ["p"], result := "out", ensures := [], requires := [] } }
def before (hidden : Option Owned) : Owned := .agg false 0 (Parts.ofList [some (u 1), some (u 3), none, hidden])
def post : Owned := .agg false 0 (Parts.ofList [some (u 2), some (u 3), some (u 9), none])
def a (w : Owned) : ArrivalAt env :=
  { store := storeOf [("xs", .owned w), ("p", .ref (pl "xs"))],
    entry := storeOf [("xs", .owned (before none)), ("p", .ref (pl "xs"))],
    history := [rootOf "p"], took := fun _ => none, place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def later : State env := (st.addNode "p1" (.ver .base) (T.arr u64)).setRoot "p^" "p1"
def v (version : Owned) : SValuation :=
  { base := fun x => some (if x == "p1" then version else before none), own := fun _ => none,
    place := (a post).place, took := (a post).took }
def covers (version : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten env later info) (a post)
    ((v version).supply [("call write 0#0", some (.owned post)), ("call write 1#0", some (.owned post))])

#guard returned later info (v (before none)) (a (before none)) (a post) && covers (before none) &&
  callCompared env later info (v (before none)) (a (before none)).store
    [{ name := "p", root := rootOf "p", held := .ref (pl "xs"), ty := T.ref (T.arr u64) }]
#guard WriteGaps.coveredBy later (a (before none)) (v (before (some (u 8)))) &&
  !returned later info (v (before (some (u 8)))) (a (before none)) (a post) && !covers (before (some (u 8)))

end Appended

/-! A referent whose measure is stored as the whole value, and a call that
writes only the measure. The function observes the measure, which says
nothing of the type's range, so the premises admit a return that leaves the
referent outside it, and no version covers that. `StateLaws.measure_inside`
excludes the setting. -/
namespace WholeMeasure

def rows : List (String × RowRegion) := [("p", { path := [], selection := .measure "len" })]
def env : StateSetting :=
  { layout rows with
    toRelSetting := { (layout rows).toRelSetting with
      hasMeasure := fun _ m => m == "len"
      measure := fun _ m w => match m, w with
        | "len", .int _ _ z => some z
        | _, _ => none }
    measurePath := fun _ _ m => if m == "len" then some [] else none }
def info : CallInfo env :=
  { callee := "first", values := [], refs := [("p", "&p")], ctx := { params := [("p", T.ref u64)] },
    contract := { params := ["p"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }
def st : State env :=
  let st := entryRoots env
    { fn := "first", params := [("p", T.ref u64, true)], ctx := { params := [("p", T.ref u64)] },
      contract := { params := ["p"], result := "out", ensures := [], requires := [] } }
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [], writes := rows.map (·.2) }) }
def a (z : Int) : ArrivalAt env :=
  { store := storeOf [("xs", o z), ("p", .ref (pl "xs"))], entry := storeOf [("xs", o 1), ("p", .ref (pl "xs"))],
    history := [rootOf "p"], took := fun _ => none, place := fun x => some (pl (if x == "p^" then "xs" else x)) }
def v : SValuation :=
  { base := fun _ => some (u 1), own := fun _ => none, place := (a 1).place, took := (a 1).took }
def covers (z : Int) : Bool :=
  WriteGaps.coveredBy (callWritten env st info) (a z) (v.supply [("call write 0#0", some (o z))])

#guard returned st info v (a 1) (a (-1)) && !covers (-1)
#guard returned st info v (a 1) (a 2) && covers 2
#guard env.measurePath u64 (u 1) "len" == some [] && (layout []).measurePath u64 (u 1) "len" == some [0]

end WholeMeasure

end CallWriteGaps

-- A new group of instances goes in a new file under `Fixtures/`, not here.
end StateCounter
