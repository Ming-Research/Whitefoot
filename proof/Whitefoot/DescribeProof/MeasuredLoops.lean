module

public import Whitefoot.DescribeProof.MeasuredPoint
public import Whitefoot.DescribeProof.FormalsApart

/-! # Measured points on the entering edge and subsequent loop iterations -/

@[expose] public section


namespace Kernel.StateProof.MeasuredPoint
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {x : MeasureHistory R src}
  {p q e : SPt} {a b first : ArrivalAt (R.setting src)}
  {prior out : SValuation → Prop} {s est : State (R.setting src)} {v initial : SValuation}
  {acts eacts : List (Act (R.setting src))} {info : HeaderInfo}

def loopStates (R : Reader) (src : SourceProgram) (q : SPt) :=
  (SymCode.nextInputs (R.symbolic src) q).filterMap fun (p, acts) =>
    (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts)

/-- The previous visit supplies the header lookup on a back edge. -/
theorem headerActs (h : MeasuredPoint x p a prior s v) (rules : MeasureRules R src)
    (route : SymCode.into (R.symbolic src) q = .header p acts info ∨
      ((p,acts) ∈ SymCode.nextInputs (R.symbolic src) q ∧
        ∃ prev last, R.Traced src x.strand x.act x.turns q prev last))
    (taken : ActsTaken (R.setting src) s acts a b prior out) :
    ∃ w, Measured (s.applyAll acts) b out w ∧ ActInputs (R.setting src) s acts a b v w ∧
      Measured.ActValues s acts a b prior v w ∧ KeepsInputs s v w := by
  have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
  rcases route with edge | ⟨mem,prev,last,old⟩
  · have shape := source_transfer_shape R src rules.reads q
    rw [edge] at shape
    have ok := forms.header _ _ _ _ _ edge h.lookup
    obtain ⟨w,m,trace,values⟩ := h.measured.afterActs rules.laws rules.cells taken ok shape
    exact ⟨w,m,trace,values,trace.keeps rules.laws h.measured.wf.wellFormed ok⟩
  · obtain ⟨t,here,_⟩ := forms.state q prev last (traced_run old)
    have code := acceptedCodeFormed R src rules.accepts rules.reads
    have ok := (FormsProof.formed_into code here).1 p acts mem s h.lookup
    obtain ⟨w,m,trace,values⟩ := h.measured.afterActs rules.laws rules.cells taken ok
      ((source_call_and_next R src rules.reads q).1 (p,acts) mem)
    exact ⟨w,m,trace,values,trace.keeps rules.laws h.measured.wf.wellFormed ok⟩

theorem loopMember (h : MeasuredPoint x p a prior s v)
    (mem : (p,acts) ∈ SymCode.nextInputs (R.symbolic src) q) :
    s.applyAll acts ∈ loopStates R src q :=
  List.mem_filterMap.mpr ⟨(p,acts),mem,by simp only [h.lookup, Option.map_some]⟩

/-- Use LoopInput.first or MeasuredHeader.next on the witness from headerActs.
Keep the raw header for the next iteration and the closed point for the body. -/
theorem headerEdge (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (headers : HeadersAccepted (R.setting src) (R.symbolic src) (R.derives src))
    (edge : SymCode.into (R.symbolic src) q = .header e eacts info)
    (lookup : stateAt (R.symbolic src) (R.derives src) e = some est)
    (trace : R.Traced src x.strand x.act x.turns q b (FromHeader (est.applyAll eacts) s info b out))
    (m : Measured s b out v)
    (hist : LoopInput (est.applyAll eacts) info (loopStates R src q) s b v)
    (available : ReadsAvailable (R.setting src)
      (headerValues (R.setting src) (R.derives src) (est.applyAll eacts) info) b info.stated
      (FromHeader (est.applyAll eacts) s info b out))
    {row : List RowEntry} {alive : String → Prop} (start : HeaderStart row alive (est.applyAll eacts) v first initial)
    (incoming : AtFormals s v (ValueAt (R.setting src) row alive b.store))
    (cuts : HeaderCuts row alive (est.applyAll eacts) s info (loopStates R src q) b v)
    (tracked : let t := headerValues (R.setting src) (R.derives src) (est.applyAll eacts) info
               ClauseSelections t (HeaderInvariants.clauseNames info) (info.stated.flatMap Stated.readUses)
                 (TracksSelection row alive t)) :
    let enter := est.applyAll eacts
    let done := FromHeader enter s info b out
    let raw := header (R.setting src) (R.derives src) enter info
    ∃ z, MeasuredHeader (R.derives src) enter info (loopStates R src q) b done z ∧
      HeaderStart row alive enter z first initial ∧ MeasuredPoint x q b done raw.readMeasures z ∧
      KeepsInputs enter v z ∧ AtFormals raw.readMeasures z (ValueAt (R.setting src) row alive b.store) := by
  have code := acceptedCodeFormed R src rules.accepts rules.reads
  obtain ⟨t,here,_⟩ := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).state
    _ _ _ (traced_run trace)
  have ok := FormalsApart.formed_nexts code here
  rw [edge] at ok
  simp only [Into.formedIn,lookup,Option.map_some,Option.getD_some,Bool.and_eq_true] at ok
  have wf := Formed.accepted_wellFormed R src rules.accepts rules.reads rules.laws
  have enter := (Identities.acts_ok rules.laws eacts est (wf e est lookup) ok.1.1.1).2
  have every : ∀ u ∈ loopStates R src q, u.WellFormed = true := by
    intro u hu
    obtain ⟨⟨point,xs⟩,mem,found⟩ := List.mem_filterMap.mp hu
    obtain ⟨st,atP,rfl⟩ := Option.map_eq_some_iff.mp found
    exact (Identities.acts_ok rules.laws xs st (wf point st atP)
      ((FormsProof.formed_into code here).1 point xs mem st atP)).2
  obtain ⟨z,raw,saved,keep,values⟩ := hist.withValues rules.laws sound (wellFormed_iff.mp enter)
    every ok.1.1.2 ok.1.2 (headers q e eacts info est edge lookup) m.input available
    ok.2.2 start incoming cuts tracked
  exact ⟨z,raw,saved,finish rules trace (by simp only [edge,transferRule,lookup,Option.map_some])
    raw.raw,keep,values.measures rules.laws raw.raw.wf.wellFormed⟩

end Kernel.StateProof.MeasuredPoint
