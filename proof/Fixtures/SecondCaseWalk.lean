import Whitefoot.OwnLiterals
import Whitefoot.WalkRealizes
import Fixtures.SecondCase

/-!
# The second program's lowered execution

The walk tests the transcription's steps with the node-specific answers.
Each path carries its own arrival records, witnesses by activation and the
conjunction of its checks so far. A failed check remains false at the leaf.
-/

namespace SecondCaseRuns
open Kernel OwnFixture SecondCaseBody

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

/-- The analysis's states on entry to the nodes of each function, as a
literal, so that the walk analyzes no body at a machine. -/
def insList : List (List (Option (AState String))) :=
  lit% secondCaseProg.zipIdx.map fun e => (analyzeBody secondCaseCells (secondCasePr e.2) e.1).pass.ins

def ins (fn : Nat) (_ : Body String) : List (Option (AState String)) := (insList[fn]?).getD []

theorem insList_eq : insList =
    secondCaseProg.zipIdx.map fun e => (analyzeBody secondCaseCells (secondCasePr e.2) e.1).pass.ins := by
  decide +kernel

theorem ins_eq (fn : Nat) (b : Body String) (h : secondCaseProg[fn]? = some b) :
    ins fn b = (analyzeBody secondCaseCells (secondCasePr fn) b).pass.ins := by
  unfold ins
  rw [insList_eq, List.getElem?_map, List.getElem?_zipIdx, h]
  simp

def rowResult (m : M) (s : Strand Pt) (f : F) :=
  execRow s.reach (Code.rowAt secondCaseLowered f.point f.act) m.store []

def noCreation : RowResult Pt → Bool
  | .ok _ _ (.create ..) => false
  | _ => true

/-- The second transcription neither begins nor waits at a statement. -/
def noStatement (m : M) (st : Strand Pt) : Bool :=
  (beginCapture secondCaseLowered m st).isNone && match st.mode with
    | .atomic .. => false
    | _ => true

/-- And no close of it waits to receive a state. -/
def noDelivery (st : Strand Pt) : Bool :=
  match st.pending with
  | .endOfLife _ (some _) :: _ => false
  | _ => true

/-- Test exactly the frame shape in RunningFrame, including its pending
list. The test also applies to nodes with no ownership question. -/
def runningAll (m : M) (test : Strand Pt → F → Bool) : Bool :=
  m.ended.isSome || m.strands.all fun s =>
    match s.pending, s.mode, s.frames with
    | [], .run, f :: _ => test s f
    | _, _, _ => true

def node (m : M) : Bool :=
  envFree secondCaseLowered m && m.record &&
    (m.strands.all fun s => noStatement m s && noDelivery s && s.frames.tail.all fun f => (captures m f).isEmpty) &&
    (statementObjectsLiveB m && handlesLiveB m && m.members.isEmpty) &&
    runningAll m fun s f =>
      frameRealizedB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } (valuation m f)
        ins m s f && noCreation (rowResult m s f) &&
        (frameFactsB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } ins m s f &&
          rowHandlesHeld secondCaseLowered m s f)

/-- Only the generated bound is used. Check the shape of the translation
before using its decision, since a general obligation can also be scoped. -/
def isBound : Obligation → Bool
  | .entails [] (.rel (.cmp .lt l r)) => Term.beq l (.name "i") && Term.beq r (.lit 64 false 4)
  | _ => false

def checkQuestion (m : M) (f : F) (b : Body String) (st : S) (a : A) (q : Query String) : Bool :=
  let fr := a.frameOf st
  let v := valuation m f
  match q.toObligation b f.point.2 st with
  | none => false
  | some o =>
    isBound o && frameReads secondCaseStateSetting fr o.rootReads &&
      o.decideIn secondCaseRelSetting fr && boundOperands fr m.store f.act v q &&
      q.holds secondCaseCells v m.store f.act

def checkQuestions (m : M) (f : F) (st : S) (a : A) : Bool :=
  match secondCaseProg[f.point.1]? with
  | none => false
  | some b => secondCaseIndices.all fun u =>
    if u.fn == f.point.1 && u.node == f.point.2 then u.questions.all (checkQuestion m f b st a)
    else true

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
private def sourcePath (p q : SourcePt) : List SourcePt :=
  if !(secondCaseSym.arrive p q).isEmpty then [q] else
    match [discardPhase, leavePhase 0, leavePhase 1].find? fun k =>
        !(secondCaseSym.arrive p { p with phase := k }).isEmpty &&
          !(secondCaseSym.arrive { p with phase := k } q).isEmpty with
    | some k => [{ p with phase := k }, q]
    | none => [q]

/-- The source edges supply fresh versions once, even where successive
lowered nodes share a header or split cleanup from a return. A returning
row supplies the value even when the caller discards it. -/
private def loweredWitness (a : A) (act : ActId)
    (pt : SourcePt) (prev : Option Wit) (result : Option Owned) : Option Wit := do
  let some w := prev | return { last := pt }
  if w.last == pt then return w
  (sourcePath w.last pt).foldlM (fun w q => do
    let [edge] := secondCaseSym.arrive w.last q | none
    let states := fun p => secondCaseStates.lookup p
    let st ← states (SPt.of q)
    let next := w.after states st edge a (witnessValuation secondCaseSource a act q)
      fun r => (a.place r).bind a.store.get?
    match edge.result with
    | some name =>
      let v ← result
      return { next with last := q, own := (name, .owned v) :: next.own.filter (·.1 != name) }
    | none => return { next with last := q }) w

def updateWits (prev m : M) (records : ArrivalState Pt) (old : Wits) : Wits :=
  (readyOf m).foldl (fun wits sf =>
    let (id, f) := sf
    let w := do
      let a ← reading.readAt records id f m
      let pt ← secondCasePointOf f.point
      loweredWitness a f.act (sourcePoint pt) (old.lookup f.act) (resultAt prev id)
    (w.toList.map fun x => (f.act, x)) ++ wits.filter (·.1 != f.act)) old

def checkFrame (m : M) (records : ArrivalState Pt) (wits : Wits) (s : Strand Pt) (f : F) : Bool :=
  match secondCaseStateAt f.point.1 f.point.2, reading.readAt records s.id f m,
      secondCasePointOf f.point, wits.lookup f.act with
  | some st, some a, some p, some w =>
    let v := witnessValuation secondCaseSource a f.act (sourcePoint p) w
    (checkCovers secondCaseStateSetting st a v id).problems.isEmpty && checkQuestions m f st a
  | _, _, _, _ => false

structure Snapshot where
  current : M
  records : ArrivalState Pt
  wits : Wits
  ok : Bool

def visit (prev m : M) (records : ArrivalState Pt) (old : Wits) (ok : Bool) : Snapshot :=
  let wits := updateWits prev m records old
  ⟨m, records, wits, ok && runningAll m (checkFrame m records wits)⟩

def initial : Snapshot :=
  visit start start (arrivalsInto reading.joinOf reading.preds reading.opens [] (startArrivals start) start) [] true

def advance (k : Snapshot) (m : M) : Snapshot :=
  visit k.current m
    (arrivalsInto reading.joinOf reading.preds reading.opens k.records (stepArrivals k.current m) m) k.wits k.ok

def leaf (k : Snapshot) (m : M) : Bool :=
  k.ok && m.trace.toList.all (fun e => e.strand == []) &&
    decide (m.ended = some [(.owned (exitStatusValue 0))]) && !m.endedByHost

/-- A depth bound is checked by the walk itself. Fuel zero rejects even
a terminal node. -/
theorem walked : walk secondCaseLowered inputs node advance leaf 128 initial start = true := by
  decide +kernel

end LoweredWalk
end SecondCaseRuns
