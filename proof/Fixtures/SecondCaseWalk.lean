import Whitefoot.OwnLiterals
import Whitefoot.WalkRealizes
import Fixtures.SecondCaseLowered

/-!
# The second program's lowered execution

The walk tests the transcription's steps with the node-specific answers.
Each path carries its own arrival records, witnesses by activation and the
conjunction of its checks so far. A failed check remains false at the leaf.
-/

namespace SecondCaseRuns
open Kernel OwnFixture SecondCaseBody

namespace LoweredWalk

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
    statementObjectsLiveB m &&
    runningAll m fun s f =>
      frameRealizedB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } (valuation m f)
        ins m s f && noCreation (rowResult m s f) &&
        frameFactsB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } ins m s f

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

def checkFrame (m : M) (records : ArrivalState Pt) (wits : Wits) (s : Strand Pt) (f : F) : Bool :=
  match secondCaseStateAt f.point.1 f.point.2, reading.readAt records s.id f m,
      secondCasePointOf f.point, wits.lookup f.act with
  | some st, some a, some p, some w =>
    let v := witnessValuation secondCaseSource a f.act (sourcePoint p) w
    (checkCovers secondCaseStateSetting st a v id).problems.isEmpty && checkQuestions m f st a
  | _, _, _, _ => false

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
    decide (m.ended = some (.owned (exitStatusValue 0))) && !m.endedByHost

/-- A depth bound is checked by the walk itself. Fuel zero rejects even
a terminal node. -/
theorem walked : walk secondCaseLowered inputs node advance leaf 128 initial start = true := by
  decide +kernel

end LoweredWalk
end SecondCaseRuns
