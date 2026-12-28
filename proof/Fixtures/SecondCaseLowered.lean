import Fixtures.Lowering
import Whitefoot.StateWitness

/-!
# The second program's lowered code and what is read of one execution of it

The lowered code of the second whole program (`secondCaseLowered`): its bodies,
the facts its judgment needs and the values of the operations chapter 7 does
not model. Beside it are the functions that read an execution of that code: the
offsets a row captures, a row's result, and the arrival records and the
versions' values at each machine. Nothing here says what an execution does.
-/

namespace SecondCaseRuns

open Kernel OwnFixture SecondCaseBody

/-- The transcription has no overlap site, so no point of it is a member's. -/
instance : PointReading OwnFixture.Pt := {}

/-- The subscript bounds [OP-4] in the written form read by
`NoHoleObserved` and the resolved form on the reference parameter. -/
def secondCaseFacts : List (Nat × Query String) :=
  [(1, iSymF), (2, iSymT)].flatMap fun (fn, i) =>
    [(fn, .ltLen i (via "values")), (fn, .ltLen i ⟨.refParam "values", []⟩)]

/-- The integers parts hold, in order. -/
def partInts : Parts → List Int
  | .full (.int _ _ z) rest => z :: partInts rest
  | .full _ rest => partInts rest
  | _ => []

/-- A patch giving the value of an operation chapter 7 does not model
(`Src.op`): the aggregate of its operands the lowering writes in its place to
binding `x` (`srcValue`) becomes `op` of their integers, and every other
write stays. -/
def opPatch (x : String) (op : List Int → Owned) : Row Pt → Row Pt :=
  patchRow (fun p h =>
    match p.root, p.path, h with
    | .binding _ y, [], .owned (.agg _ _ ps) => if y == x then .owned (op (partInts ps)) else h
    | _, _, _ => h) id

/-- `a +wrap b` of `u64`s [OP-17]. -/
def wrapAdd : List Int → Owned
  | [a, b] => .int 64 false ((a + b) % 18446744073709551616)
  | _ => .unit

/-- `a +wrap b + 1`, a wrong sum the controls give `fill`. -/
def wrapAddOne : List Int → Owned
  | [a, b] => .int 64 false ((a + b + 1) % 18446744073709551616)
  | _ => .unit

/-- The loop's advance of its binder by one. -/
def succOf : List Int → Owned
  | [a] => .int 64 false ((a + 1) % 18446744073709551616)
  | _ => .unit

/-- A counted loop's test `a < b`. -/
def below : List Int → Owned
  | [a, b] => Owned.bool (decide (a < b))
  | _ => .unit

/-- The test `a == b`. -/
def same : List Int → Owned
  | [a, b] => Owned.bool (a == b)
  | _ => .unit

/-- The values of the operations of the transcription, at the nodes that
compute them, `fill`'s sum by `add`. -/
def secondCasePatches (add : List Int → Owned) : List (Pt × (Row Pt → Row Pt)) := [
  ((0, 3), opPatch testM same),
  ((1, 0), opPatch moreF below),
  ((1, 2), opPatch vF add),
  ((1, 4), opPatch iF succOf),
  ((1, 5), opPatch moreF below),
  ((2, 1), opPatch moreT below),
  ((2, 4), opPatch sumT wrapAdd),
  ((2, 5), opPatch iT succOf),
  ((2, 6), opPatch moreT below)]

/-- The transcription lowered, with the facts its judgment needs and the
values of its operations. -/
def secondCaseLowered : Lowered :=
  { prog := secondCaseProg, facts := secondCaseFacts, patch := secondCasePatches wrapAdd }

/-- Both spellings of the bound must compare the same operands as the
translated obligation `i < 4`, even when two different offsets both fit. -/
def boundOperands (fr : RelFrame secondCaseRelSetting) (store : Store)
    (act : ActId) (val : Valuation) : Query String → Bool
  | .ltLen offset base =>
    evalInt secondCaseRelSetting fr (.name "i") == some (Int.ofNat (val offset)) &&
    lenOf secondCaseCells val store act base == some 4 &&
    (offset :: base.steps.flatMap StepR.syms).all fun i => !i.keyed
  | _ => false

namespace LoweredWalk

abbrev M := Machine Pt
abbrev F := Frame Pt
abbrev S := State secondCaseStateSetting
abbrev A := ArrivalAt secondCaseStateSetting
abbrev Wits := List (ActId × Wit)
abbrev reading := secondCaseReading (P := Pt)
abbrev start : M := Machine.start secondCaseLowered
abbrev inputs := ({} : Env).unordered

/-- Only the formation in the current node reads a fresh offset. -/
def captures (m : M) (f : F) : Vals :=
  readSyms secondCaseLowered m [] f.act f.point.1 f.point.2

def valuation (m : M) (f : F) : Valuation := valOf (captures m f) f.act

def rowResult (m : M) (s : Strand Pt) (f : F) :=
  execRow s.reach (Code.rowAt secondCaseLowered f.point f.act) m.store []

def noCreation : RowResult Pt → Bool
  | .ok _ _ (.create ..) => false
  | _ => true

def sourcePoint (p : SPt) : SourcePt := { fn := p.fn, pos := p.pos, phase := p.phase }

/-- The result of the returning row before the caller resumes. -/
def resultAt (m : M) (id : StrandId) : Option Owned := do
  let strand ← m.strand? id
  let f ← strand.frames.head?
  let .ok _ _ (.ret [v]) := rowResult m strand f | none
  return v

/-- The source points one lowered edge passes: its target, after the point at
which a call statement ends its discarded result's binding (`discardPhase`) or
a test's edge leaves its scope (`leavePhase`), which the lowered body has no
node for. -/
def sourcePath (p q : SourcePt) : List SourcePt :=
  if !(secondCaseSym.arrive p q).isEmpty then [q] else
    match [discardPhase, leavePhase 0, leavePhase 1].find? fun k =>
        !(secondCaseSym.arrive p { p with phase := k }).isEmpty &&
          !(secondCaseSym.arrive { p with phase := k } q).isEmpty with
    | some k => [{ p with phase := k }, q]
    | none => [q]

/-- The values the versions one source edge makes have, read at the machine
that arrived over it. A returning row supplies the value even when the caller
discards it. -/
def edgeWitness (a : A) (act : ActId) (result : Option Owned) (w : Wit) (q : SourcePt) : Option Wit := do
  let [edge] := secondCaseSym.arrive w.last q | none
  let states := fun p => secondCaseStates.lookup p
  let st ← states (SPt.of q)
  let next := w.after states st edge a (witnessValuation secondCaseSource a act q)
    fun r => (a.place r).bind a.store.get?
  match edge.result with
  | some name =>
    let v ← result
    return { next with last := q, own := (name, .owned v) :: next.own.filter (·.1 != name) }
  | none => return { next with last := q }

/-- The source edges supply fresh versions once, even where successive
lowered nodes share a header or split cleanup from a return. -/
private def loweredWitness (a : A) (act : ActId)
    (pt : SourcePt) (prev : Option Wit) (result : Option Owned) : Option Wit := do
  let some w := prev | return { last := pt }
  if w.last == pt then return w
  (sourcePath w.last pt).foldlM (edgeWitness a act result) w

def updateWits (prev m : M) (records : ArrivalState Pt) (old : Wits) : Wits :=
  (readyOf m).foldl (fun wits sf =>
    let (id, f) := sf
    let w := do
      let a ← reading.readAt records id f m
      let pt ← secondCasePointOf f.point
      loweredWitness a f.act (sourcePoint pt) (old.lookup f.act) (resultAt prev id)
    (w.toList.map fun x => (f.act, x)) ++ wits.filter (·.1 != f.act)) old

structure Snapshot where
  current : M
  records : ArrivalState Pt
  wits : Wits
  ok : Bool

end LoweredWalk
end SecondCaseRuns
