import Whitefoot.DescribeProof.CallWriteApart
import Whitefoot.DescribeProof.Others.Edges
import Whitefoot.DescribeProof.PointEdges
import Whitefoot.DescribeProof.Returns.Binding

/-!
# Ordinary bindings at every cut of the continuation
-/

namespace Kernel.DescribeProof.Returns

open OwnWriteApart Formed

variable {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
  {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
  {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}

/-- Only the calling machine needs a description here. No value or
history of an actual return is used to obtain the binding placement. -/
theorem binding_at_cut {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : StepStaysCovered)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (past : DescribedSoFar (R := R) src env start received made earlier)
    (ready : Ready made s g)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (same : a1.sameBut a2) {held : Held} {first rest : List (Act (R.setting src))}
    {r : String} {path : SPath} {kind : WriteKind} {ver : String}
    (cut : after = first ++ .write r path kind ver :: rest) {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) first a2 b
      (FromCall (st.applyAll before) info a1 a2 held args) out)
    {u : SValuation} (hu : out u)
    (cov : CoversUnder (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b u)
    (ordinary : ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first).formal? r = none)
    (binding : referentBinding r = none) :
    WriteBackApart ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) u b
      (.write r path kind ver) := by
  have runs := h.runsAt free (newest_reached past.execution)
  have noTail := EntryRows.noTransfer_before runs.toLandsAt covered past
  have outside := EntryRecords.reading_outside runs.toLandsAt noTail past.execution ready
  obtain ⟨i, j, body, fn, view, n, o, node⟩ := nodeRow_of runs (h.rowsApart free past.inOrder) ready
  obtain ⟨rt, reaches⟩ := reach frames R w permits src env start received h free made earlier past s g ready
    i j node.node body fn view n o node.code node.view
  obtain ⟨closed, formed⟩ := continuation_acts h.accepts h.reads at_
  rw [cut, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have one := (Bool.and_eq_true.mp formed.2).1
  have shut : Opening.Closed first := fun act mem => closed act (cut.symm ▸ List.mem_append_left _ mem)
  have placed := closed_places taken shut (same.2.1.trans at_.place) ⟨u, hu, cov⟩
  exact binding_writeback reaches outside (fun x => .inl (congrFun placed x)) h.laws cov
    (formed_rooted one rfl) ordinary binding path kind ver

end Kernel.DescribeProof.Returns
