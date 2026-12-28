import Fixtures.SecondCaseQuiet

/-!
# The second program's lowered execution

The walk tests the transcription's steps with the node-specific answers.
Each path carries its own arrival records, witnesses by activation and the
conjunction of its checks so far. A failed check remains false at the leaf.
-/

namespace SecondCaseRuns
open Kernel OwnFixture SecondCaseBody

namespace LoweredWalk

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
theorem walked : walk secondCaseLowered inputs nodeB advance leaf 128 initial start = true := by
  decide +kernel

end LoweredWalk
end SecondCaseRuns
