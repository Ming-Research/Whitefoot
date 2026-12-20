import Whitefoot.SecondCaseState
import Whitefoot.StateAnswers
import Whitefoot.OpJudgments
import Whitefoot.OwnStatements

/-!
# The second whole program as chapter 7 judges it

The program of `SecondCase.lean`, transcribed by hand into the bodies chapter
7 judges (`secondCaseProg`), as the fixtures transcribe their cases
(`Fixtures/OwnershipCases.lean`): every binding of the source, by the name
the construct table and part L8 give it (`binderName`), each place it forms,
each call with the paths its callee's row writes, and each scope its
statements leave. Chapter 7's events have no operation: a node that computes
a value from operands lists them as an aggregate's parts, which the
judgment reads as the node's reads; the value written is the run's
(`Fixtures/SecondCase.lean` gives it). A condition is the Bool binding its
branch tests, a counted loop's test the Bool `%more` its header branches on,
recomputed before each backedge, and `array_filled` the storage value it
returns, in part L4's layout of a storage [WIN-1].

Part L8's states answer the questions chapter 7's judgments ask of these
bodies (`secondCasePr`, by `prOfStates`): a node's state is the state of the
source point the node transcribes (`secondCasePointOf`). The cells chapter 7
reads stand for chapter 6's (L3, #762) (`secondCaseCells`).
`research/investigations/places-and-progress/SECOND-CASE.md` lists each
stand-in with its rule, owner and the points it is used at.
-/

namespace Kernel

namespace SecondCaseBody

/-- A binding's whole value. -/
def cWhole (x : String) : RPlace String := ⟨.binding x, []⟩

/-- Element `i` of the array a reference variable names. -/
def cElem (r : String) (i : Sym) : RPlace String := ⟨.binding r, [.deref, .index "Array<u64>" i]⟩

/-- A bare use of a binding. -/
def cUse (x : String) : Leaf String := .use (cWhole x) .bare

/-- A `u64`. -/
def cU64 (n : Nat) : Owned := .int 64 false n

/-- A node. -/
def cNode (evs : List (Ev String)) (succ : List Nat) (back : Option Nat := none)
    (counted : Option String := none) : Node String :=
  { evs, succ, back, counted }

/-- The four zero elements in machine storage [WIN-1]. -/
def cZeros : Owned := .fullArray (List.replicate 4 (cU64 0))

/-- L4 reserves names beginning with `%` for the machine (`namesFormed`).
The transcription gives the rows' hidden captures a distinct local name.
Source bindings keep their names [FORM-3]. -/
def localName (r : String) : String := if r.startsWith "%" then "local" ++ r else r

/-- `main`'s bindings. -/
def valuesM : String := binderName "values" [0]
def sumM : String := binderName "sum" [2]
def testM : String := localName (binderName "%test" [3])

/-- `fill`'s bindings. -/
def lowerF : String := localName (binderName "%lower" [0])
def upperF : String := localName (binderName "%upper" [0])
def iF : String := binderName "i" [0, 0]
def moreF : String := localName (binderName "%more" [0])
def vF : String := binderName "v" [0, 0, 0]

/-- `total`'s bindings. -/
def sumT : String := binderName "sum" [0]
def lowerT : String := localName (binderName "%lower" [1])
def upperT : String := localName (binderName "%upper" [1])
def iT : String := binderName "i" [1, 0]
def moreT : String := localName (binderName "%more" [1])
def vT : String := binderName "v" [1, 0, 0]

/-- The captured offset of `fill`'s subscript, read from its loop's binder. -/
def iSymF : Sym := .at 100

/-- The captured offset of `total`'s subscript. -/
def iSymT : Sym := .at 200

end SecondCaseBody

open SecondCaseBody in
/-- The program as chapter 7 judges it: `main` (0), `fill` (1), `total` (2).
In `main`, node 3 computes `sum == 18_u64` into `%test`; in `fill`, node 0
binds the loop's captures, its binder and its first test, node 2 computes
`base +wrap i`, node 3 writes `values^[i]`, node 4 advances `i` and node 5
tests again before the backedge; `total` is laid out alike, node 4 adding
`v` to `sum`. -/
def secondCaseProg : Program String := [
  { locals := [(valuesM, "Array<u64>", .own), (sumM, "u64", .own), (testM, "bool", .own)],
    nodes := [
      cNode [.init valuesM (.leaf (.lit cZeros))] [1],
      cNode [.call 1 [.ref (cWhole valuesM), .own (.lit (cU64 4)), .own (.lit (cU64 3))] [cWhole valuesM] none false] [2],
      cNode [.call 2 [.ref (cWhole valuesM)] [] (some sumM) false] [3],
      cNode [.init testM (.agg false 0 [cUse sumM, .lit (cU64 18)])] [4],
      cNode [.branch (cWhole testM)] [5, 7],
      cNode [.scopeExit [[valuesM, sumM, testM]]] [6],
      cNode [.ret (some (.leaf (.lit (exitStatusValue 0)))) none] [],
      cNode [.scopeExit [[valuesM, sumM, testM]]] [8],
      cNode [.ret (some (.leaf (.lit (exitStatusValue 1)))) none] []] },
  { params := [("values", "Array<u64>", .ref), ("count", "u64", .own), ("base", "u64", .own)],
    locals := [(lowerF, "u64", .own), (upperF, "u64", .own), (iF, "u64", .own), (moreF, "bool", .own),
      (vF, "u64", .own)],
    syms := [(iSymF, iF)],
    row := [⟨.writes, ⟨"values", []⟩⟩],
    nodes := [
      cNode [.init lowerF (.leaf (.lit (cU64 0))), .init upperF (.leaf (cUse "count")), .init iF (.leaf (cUse lowerF)),
        .init moreF (.agg false 0 [cUse iF, cUse upperF])] [1],
      cNode [.branch (cWhole moreF)] [2, 6] none (some iF),
      cNode [.init vF (.agg false 0 [cUse "base", cUse iF])] [3],
      cNode [.assign (cElem "values" iSymF) (.leaf (cUse vF)), .scopeExit []] [4],
      cNode [.assign (cWhole iF) (.agg false 0 [cUse iF]), .scopeExit []] [5],
      cNode [.assign (cWhole moreF) (.agg false 0 [cUse iF, cUse upperF]), .scopeExit [[vF]]] [] (some 1),
      cNode [.scopeExit [[lowerF, upperF, iF, moreF, "count", "base"]]] [7],
      cNode [.ret (some (.leaf (.lit .unit))) none] []] },
  { params := [("values", "Array<u64>", .ref)],
    locals := [(sumT, "u64", .own), (lowerT, "u64", .own), (upperT, "u64", .own), (iT, "u64", .own),
      (moreT, "bool", .own), (vT, "u64", .own)],
    syms := [(iSymT, iT)],
    result := some "u64",
    row := [⟨.reads, ⟨"values", []⟩⟩],
    nodes := [
      cNode [.init sumT (.leaf (.lit (cU64 0)))] [1],
      cNode [.init lowerT (.leaf (.lit (cU64 0))), .init upperT (.leaf (.lit (cU64 4))), .init iT (.leaf (cUse lowerT)),
        .init moreT (.agg false 0 [cUse iT, cUse upperT])] [2],
      cNode [.branch (cWhole moreT)] [3, 7] none (some iT),
      cNode [.init vT (.leaf (.use (cElem "values" iSymT) .bare))] [4],
      cNode [.assign (cWhole sumT) (.agg false 0 [cUse sumT, cUse vT]), .scopeExit []] [5],
      cNode [.assign (cWhole iT) (.agg false 0 [cUse iT]), .scopeExit []] [6],
      cNode [.assign (cWhole moreT) (.agg false 0 [cUse iT, cUse upperT]), .scopeExit [[vT]]] [] (some 2),
      cNode [.scopeExit [[lowerT, upperT, iT, moreT]]] [8],
      cNode [.ret (some (.leaf (cUse sumT))) none] []] }]

/-- The cells chapter 7 reads of the program's types, standing for chapter
6's (L3, #762), with the values the fixtures' table gives these types: the
integers, `unit` and the prelude's `Bool` copy; the exit status is a copy
struct of a `u8`; `Array<u64>` is a copy array of `u64`s whose subscript
selects slot `i` and whose ranges are contiguous [TYPE-12]. -/
def secondCaseCells : TypeCells String where
  copy t := t == "u64" || t == "u8" || t == "unit" || t == "bool" || t == "Status" || t == "Array<u64>"
  dropStatus _ := .allowed
  fields t := if t == "Status" then ["u8"] else []
  variants t := if t == "bool" then [[], []] else []
  elem t := if t == "Array<u64>" then some "u64" else none
  window _ := false
  subscript _ := directSubscript
  rangeKind t := if t == "Array<u64>" then some .contiguous else none
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive t := t == "u64" || t == "u8" || t == "unit"
  releaseAction _ := false
  word := "u64"

/-- Source point on entry to each lowered node [GRAM-13]. The test at the
backedge and the following branch see the same new header values. -/
def secondCasePointOf : Nat × Nat → Option SPt
  | (0, 0) => some { fn := "main", pos := [0] }
  | (0, 1) => some { fn := "main", pos := [1] }
  | (0, 2) => some { fn := "main", pos := [2] }
  | (0, 3) | (0, 4) => some { fn := "main", pos := [3] }
  | (0, 5) | (0, 6) => some { fn := "main", pos := [3, 0, 0] }
  | (0, 7) | (0, 8) => some { fn := "main", pos := [4] }
  | (1, 0) => some { fn := "fill", pos := [0] }
  | (1, 1) | (1, 5) => some { fn := "fill", pos := [0], phase := 2 }
  | (1, 2) => some { fn := "fill", pos := [0, 0, 0] }
  | (1, 3) => some { fn := "fill", pos := [0, 0, 1] }
  | (1, 4) => some { fn := "fill", pos := [0], phase := 3 }
  | (1, 6) | (1, 7) => some { fn := "fill", pos := [1] }
  | (2, 0) => some { fn := "total", pos := [0] }
  | (2, 1) => some { fn := "total", pos := [1] }
  | (2, 2) | (2, 6) => some { fn := "total", pos := [1], phase := 2 }
  | (2, 3) => some { fn := "total", pos := [1, 0, 0] }
  | (2, 4) => some { fn := "total", pos := [1, 0, 1] }
  | (2, 5) => some { fn := "total", pos := [1], phase := 3 }
  | (2, 7) | (2, 8) => some { fn := "total", pos := [2] }
  | _ => none

/-- The symbolic code has no join inputs. Read ordinary and referent roots
in the activation, with the hidden names of the transcription [STATE-1]. -/
def secondCaseReading {P : Type} : ArrivalReading secondCaseStateSetting P where
  history _ := ()
  joinOf _ := none
  preds _ := []
  referent := referentBinding
  binding := SecondCaseBody.localName

/-- The state on entry to the node. Every return follows a separate
scope exit in this transcription. Remove its ended source roots while
keeping the values and facts, including the result of `total` [STATE-3]. -/
def secondCaseStateIn (states : List (SPt × State secondCaseStateSetting)) (fn j : Nat) :
    Option (State secondCaseStateSetting) := do
  let pt ← secondCasePointOf (fn, j)
  let st ← states.lookup pt
  let b ← secondCaseProg[fn]?
  let n ← b.nodes[j]?
  match n.evs with
  | [.ret ..] =>
    let prev ← b.nodes[j - 1]?
    guard (prev.succ == [j])
    let [.scopeExit scopes] := prev.evs | none
    let ends := scopes.flatten
    return st.roots.foldl (fun acc e =>
      if ends.contains (SecondCaseBody.localName e.1) then acc.leave e.1 else acc) st
  | _ => return st

/-- Every point's state of the program's symbolic code. -/
def secondCaseStates : List (SPt × State secondCaseStateSetting) := statesOf secondCaseSym secondCaseDerives

/-- The state of each node of `secondCaseProg`. -/
def secondCaseStateAt : Nat → Nat → Option (State secondCaseStateSetting) := secondCaseStateIn secondCaseStates

/-- The states without the entry requirement. The body events and source
positions are unchanged. -/
def secondCaseUnboundStates : List (SPt × State secondCaseStateSetting) :=
  statesOf (secondCaseSymOf secondCaseUnboundSource) secondCaseDerives

namespace SecondCaseBody

/-- A written index step and its enclosing access [OP-4]. Keep every
occurrence, including unsupported ones, for the projection check. -/
structure IndexUse where
  fn : Nat
  node : Nat
  place : RPlace String
  base : RPlace String
  offset : Sym
  inTarget : Bool
  atEntry : Bool

/-- SET-1 judges a target after its right side. W copies a bare local
whose type has copy. This preserves both the reference and the offset. -/
def copiesLocal (b : Body String) : Src String → Bool
  | .leaf (.use ⟨.binding x, []⟩ .bare) =>
    b.locals.any fun (y, ty, mode) => x == y && mode == .own && secondCaseCells.copy ty
  | _ => false

/-- Read every index in every place of the event. The first place of an
assignment is its target. Later events would need intervening acts. -/
def indicesOf (b : Body String) (fn j k : Nat) (e : Ev String) : List IndexUse :=
  e.places.zipIdx.flatMap fun (p, pos) =>
    let (target, unchanged) := match e with
      | .assign _ rhs => (pos == 0, copiesLocal b rhs)
      | .init .. => (false, true)
      | _ => (false, false)
    p.steps.zipIdx.filterMap fun (step, n) =>
      match step with
      | .index _ i =>
        some { fn, node := j, place := p, base := p.take n, offset := i,
               inTarget := target, atEntry := k == 0 && unchanged }
      | _ => none

/-- Resolve the written base through the holder on entry [REF-1]. An
unknown target, a cover or multiple alternatives need a different projection. -/
def IndexUse.resolved (u : IndexUse) (pr : Nat → Nat → Query String → Bool) : Option (RPlace String) := do
  let b ← secondCaseProg[u.fn]?
  let an := analyzeBody secondCaseCells (pr u.fn) b
  let st ← (an.pass.ins[u.node]?).join
  let [.path p] := resolve st u.base | none
  guard (!p.hasDeref)
  return p

/-- Collect the written and resolved questions from the events alone.
Resolve with negative answers first to avoid a dependency on the very
answers being collected. An absent resolution fails the site below. -/
def IndexUse.questions (u : IndexUse) : List (Query String) :=
  let q := Query.ltLen u.offset u.base
  q :: (((u.resolved (fun _ _ _ => false)).toList.map (Query.ltLen u.offset)).filter fun r => !(r == q))

/-- The extra base supplies at most one other question. Comparing it
with the written question gives the same list as deduplicating both. -/
theorem IndexUse.questions_eq (u : IndexUse) :
    u.questions =
      ((u.base :: (u.resolved (fun _ _ _ => false)).toList).map (Query.ltLen u.offset)).eraseDups := by
  unfold questions
  rw [List.map_cons, List.eraseDups_cons]
  cases u.resolved (fun _ _ _ => false) with
  | none => rfl
  | some p =>
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
    split <;> rfl

end SecondCaseBody

open SecondCaseBody

/-- The bound sites in function, node, event, place and step order [OP-4]. -/
def secondCaseIndices : List IndexUse :=
  secondCaseProg.zipIdx.flatMap fun (b, fn) =>
    b.nodes.zipIdx.flatMap fun (n, j) =>
      n.evs.zipIdx.flatMap fun (e, k) => indicesOf b fn j k e

-- spec OWN-7 18ea38e63dd9d22d
/-- W gives affirmative answers only on generated questions at this node.
Each yes is derived from the corresponding source state [OWN-7, OP-4]. -/
def secondCasePrIn (states : List (SPt × State secondCaseStateSetting)) (fn j : Nat) (q : Query String) : Bool :=
  (secondCaseIndices.any fun u => u.fn == fn && u.node == j && u.questions.contains q) &&
    prOfStates secondCaseDerives secondCaseProg (secondCaseStateIn states) fn j q

/-- Chapter 7's answers for W. -/
def secondCasePr : Nat → Nat → Query String → Bool := secondCasePrIn secondCaseStates

namespace SecondCaseBody

/-- Exact correspondence with the logical bound of the chapter 8 site: the
obligation `judgeOp4` forms there, from the cells of the base's type.
Only the two terms of a strict comparison may discharge it [OP-4]. -/
def matchesBound (site : SubscriptSite) (goal : Rel) : Bool :=
  let inv := Inventory.of []
  match boundsObligation (rowOf inv (subscriptBase inv site.base)).subscript site, goal with
  | .cmp .lt a b, .cmp .lt x y => a.beq x && b.beq y
  | _, _ => false

/-- Project the types and terms from the source state. Check that resolution
is stable under the actual answers and that both spellings ask for this
site's obligation [OP-4, SET-1]. -/
def IndexUse.project (u : IndexUse) (b : Body String) (st : State secondCaseStateSetting)
    (pr : Nat → Nat → Query String → Bool) : Option SubscriptSite := do
  guard u.atEntry
  let p ← u.resolved (fun _ _ _ => false)
  guard (u.resolved pr == some p)
  let (baseTerm, ty) ← placeTerm b u.node st u.base
  let base ← MT.ownedTy? ty
  let offsetTerm ← symTerm b u.node st u.offset
  let x ← b.syms.lookup u.offset
  let offset ← (st.rootTyOf x).bind MT.ownedTy?
  let site : SubscriptSite :=
    { base, offset, offsetTerm, baseTerm, lenTerm := some (lenTerm secondCaseStateSetting ty baseTerm),
      inTarget := u.inTarget }
  guard (u.questions.all fun q =>
    match q.toObligation b u.node st with
    | some (.entails [] (.rel g)) => matchesBound site g
    | _ => false)
  return site

/-- A failed projection, the actual OP-4 rejection including its payload,
or a missing static premise of `NoHoleObserved`. -/
inductive IndexFailure where
  | projection
  | op4 (verdict : Verdict)
  | selection

/-- One verdict per occurrence. The adapter gives the one judgment the
state's answer only for this site's bound [OP-4]. Also check every written
prefix and the remaining static conditions of WIN-1. -/
def IndexUse.failure (u : IndexUse) (states : List (SPt × State secondCaseStateSetting))
    (pr : Nat → Nat → Query String → Bool) : Option IndexFailure := Id.run do
  let some b := secondCaseProg[u.fn]? | return some .projection
  let some st := secondCaseStateIn states u.fn u.node | return some .projection
  let some site := u.project b st pr | return some .projection
  let answer := pr u.fn u.node
  let verdict := judgeOp4 (Inventory.of []) (fun goal =>
    if matchesBound site goal && u.questions.all answer then .derived else .unproved) site
  if !verdict.accepts then return some (.op4 verdict)
  if !(boundedIn answer u.place && variantsProved answer u.place &&
       stepsTyped secondCaseCells b u.place && !namesPart u.place) then return some .selection
  return none

end SecondCaseBody

end Kernel
