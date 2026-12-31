module

public import Whitefoot.DescribeProof.MeasuredPoint
public import Whitefoot.DescribeProof.Returns.History

/-! # Local invariants, returns and other strands on the same history -/

@[expose] public section


namespace Kernel.StateProof.MeasuredPoint
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {x : MeasureHistory R src} {p q : SPt}
  {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
  {s : State (R.setting src)} {v : SValuation} {acts : List (Act (R.setting src))}

/-- The selection in a local clause uses the completed contents at the
end of its acts, before the local clause or its measures are added. -/
theorem invariant (h : MeasuredPoint x p a prior s v) (rules : MeasureRules R src)
    {row : List RowEntry} {alive : String → Prop} {inv : LocalInvariant} {site : String}
    (sound : DerivesSound (R.setting src) (R.derives src))
    (edge : SymCode.into (R.symbolic src) q = .invariant p acts inv site)
    (taken : ActsTaken (R.setting src) s acts a b prior out)
    (apart : (s.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable (R.setting src) (s.applyAll acts) b [.rel inv.rel] out)
    (held : ReadsHeld (R.setting src) (s.applyAll acts) b ((s.applyAll acts).readsFor [.rel inv.rel]))
    (start : AtFormals s v (ValueAt (R.setting src) row alive a.store)) (support : ActsSupport row x.act s acts a prior)
    (tracked : ClauseSelections (s.applyAll acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
      (TracksSelection row alive (s.applyAll acts))) :
    let t := s.applyAll acts
    let raw := t.localInvariant (R.derives src) inv site
    ∃ u w, ActInputs (R.setting src) s acts a b v u ∧ Measured t b out u ∧
      Measured raw b (FromInput t b out) w ∧ MeasuredPoint x q b (FromInput t b out) raw.readMeasures w ∧
      KeepsInputs s v w ∧ AtFormals raw.readMeasures w (ValueAt (R.setting src) row alive b.store) := by
  have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
  have ok := forms.invariant _ _ _ _ _ _ edge h.lookup
  have shape := source_transfer_shape R src rules.reads q
  rw [edge] at shape
  obtain ⟨u,mid,trace,carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok shape
  have values := carry start support
  obtain ⟨w,m,keep⟩ := mid.invariant rules.laws site sound apart available held
    (fun u hu b y sel hy len => selected_of_tracked rules.laws mid.covered values (tracked u hu b y sel hy len))
  refine ⟨u,w,trace,mid,m,finish rules (.along _ _ _ _ _ _ _ h.trace
    (.invariant q p acts inv site s a b prior out edge h.lookup taken)
    (.invariant q p acts inv site s a b prior out edge h.lookup (traced_run h.trace) taken apart available held))
    ?_ m,trace.keeps_after rules.laws h.measured.wf.wellFormed ok keep,
    values.invariant rules.laws mid.wf.wellFormed _ inv site keep⟩
  simp only [edge,transferRule,h.lookup,Option.map_some]

/-- Keep the actual call end as well as both act traces and the intervening
write supply. The caller resumes under the result and clause batch. -/
theorem returned (h : MeasuredPoint x p a prior s v) (rules : MeasureRules R src)
    {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q b out)
    (ended : R.CallEnded src x.strand x.act x.turns p q a a1 args a2) :
    ∃ before info after params result view u z w,
      SymCode.into (R.symbolic src) q = .continuation p before info after ∧
      ActInputs (R.setting src) s before a a1 v u ∧ Measured (s.applyAll before) a1 args u ∧
      CallReturned (R.setting src) (s.applyAll before) info u a1 { a2 with history := view } params result ∧
      Measured.ReturnSupply (s.applyAll before) info a1 { a2 with history := view } params result u z ∧
      let t := callContinuation (R.setting src) (s.applyAll before) info
      Measured t a2 (FromCall (s.applyAll before) info a1 a2 result.held args) z ∧
      ActInputs (R.setting src) t after a2 b z w ∧ Measured (t.applyAll after) b out w ∧
      MeasuredPoint x q b out (t.applyAll after).readMeasures w ∧ KeepsInputs s v w ∧
      ∀ row alive, AtFormals s v (ValueAt (R.setting src) row alive a.store) → ActsSupport row x.act s before a prior →
        ReturnCuts row alive (s.applyAll before) info u a1 a2 →
        ActsSupport row x.act t after a2 (FromCall (s.applyAll before) info a1 a2 result.held args) →
        AtFormals (t.applyAll after).readMeasures w (ValueAt (R.setting src) row alive b.store) := by
  have trace := Reader.Traced.returned _ _ _ _ _ _ _ _ _ _ h.trace back ended
  cases back with
  | mk _ _ before after info st _ _ _ _ _ _ _ params result view edge atP first call res posts invs last =>
    obtain rfl := Option.some.inj (atP.symm.trans h.lookup)
    have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
    obtain ⟨pre,ok,post⟩ := forms.call _ _ _ _ _ _ edge h.lookup
    have shape := (source_call_and_next R src rules.reads q).2 _ _ _ _ edge
    obtain ⟨u,arg,left,argsBefore⟩ := h.measured.afterActs rules.laws rules.cells first pre
      (fun act mem => shape act (List.mem_append_left _ mem))
    obtain ⟨done,passed⟩ := call u arg.input arg.covered
    obtain ⟨z,supply,ret,kept⟩ := arg.returned_to rules.laws ok a2 view done passed res posts invs
    obtain ⟨w,raw,right,argsAfter⟩ := ret.afterActs rules.laws rules.cells last post
      (fun act mem => shape act (List.mem_append_right _ mem))
    refine ⟨before,info,after,params,result,view,u,z,w,edge,left,arg,done,supply,ret,right,raw,
      finish rules trace ?_ raw,?_,?_⟩
    · simp only [edge,transferRule,h.lookup,Option.map_some]
    · obtain ⟨adds,wf⟩ := callContinuation_wf rules.laws arg.wf ok
      exact left.keeps_after rules.laws h.measured.wf.wellFormed pre
        (Identities.keeps_trans kept (Identities.keeps_down arg.wf.wellFormed wf.wellFormed adds.nodes
          (right.keeps rules.laws wf.wellFormed post)))
    intro row alive start preSupport cuts postSupport
    have values := supply.values arg rules.laws ok done passed (argsBefore start preSupport)
      ⟨cuts.apart, cuts.changed, cuts.window⟩
    exact (argsAfter values postSupport).measures rules.laws raw.wf.wellFormed

theorem settles (rules : MeasureRules R src) {f : Frame SourcePt}
    (h : MeasuredPoint x (SPt.of f.point) a prior s v)
    (ready : Ready (x.ms x.n) x.strand f ∨ Reader.WaitsAtGuard (x.ms x.n) x.strand f) (act : f.readAct = x.act)
    (same : b = R.reading src (x.ms x.n) ((List.range x.n).reverse.map x.ms) x.strand f)
    (settled : Settles (R.symbolic src) (R.derives src) (SPt.of f.point) prior a b)
    (valid : R.ValidFrom src x.act (SPt.of f.point) a b) (took : b.took = a.took) :
    MeasuredPoint x (SPt.of f.point) b prior s v ∧
      ∀ row alive, AtFormals s v (ValueAt (R.setting src) row alive a.store) →
        AtFormals s v (ValueAt (R.setting src) row alive b.store) := by
  subst b
  have away := settled.2.2 s h.lookup v h.measured.input h.measured.covered
  exact ⟨⟨.settles _ _ f a prior h.trace ready act settled valid took,h.lookup,
    h.measured.others rules.laws settled.1 settled.2.1 took away⟩,fun _ _ old => values_untouched old away⟩

end Kernel.StateProof.MeasuredPoint
