module

public import Whitefoot.DescribeProof.MeasureHeaders
public import Whitefoot.StateProof.MeasuredArrival

/-! # The entering values carried between actual header arrivals -/

@[expose] public section


namespace Kernel.StateProof
open Extend ReferentVersions

variable {σ : StateSetting} {enter s : State σ} {a prev : ArrivalAt σ} {v w : SValuation}
  {prior last : SValuation → Prop} {nexts : List (State σ)} {h : HeaderInfo}
  {derive : State σ → Obligation → Bool}

/-- On a later iteration the entering state need no longer cover the store.
Its old reads and carried forms still have their types. -/
structure LoopInput (enter : State σ) (h : HeaderInfo) (nexts : List (State σ))
    (s : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop where
  arrival : HeaderArrival σ enter h nexts s a v
  typed : MeasuresTyped σ enter v
  carried : CarriedTyped enter v

/-- Keep the incoming valuation separately from the raw header valuation. -/
structure MeasuredHeader (derive : State σ → Obligation → Bool) (enter : State σ)
    (h : HeaderInfo) (nexts : List (State σ)) (a : ArrivalAt σ)
    (last : SValuation → Prop) (w : SValuation) : Prop where
  raw : Measured (header σ derive enter h) a last w
  earlier : ∃ s v, LoopInput enter h nexts s a v ∧ KeepsInputs enter v w

theorem LoopInput.first {row : List RowEntry} {alive : String → Prop} (m : Measured enter a prior v)
    (values : AtFormals enter v (ValueAt σ row alive a.store))
    (binder : BinderHolds σ h enter a false)
    (summary : ∀ u, prior u → CoversUnder σ enter a u → SummaryInputs σ enter enter h u a)
    (ends : ReadsHeld σ enter a (enter.valueReads h.endpoints))
    (batch : ReadsHeld σ (baseBatchState enter h) a ((baseBatchState enter h).readsFor h.stated))
    (sources : ∀ u, prior u → CoversUnder σ enter a u →
      ReadSources σ (baseBatchState enter h) u a (h.stated.flatMap Stated.readUses)) :
    LoopInput enter h nexts enter a v ∧ HeaderStart row alive enter v a v :=
  ⟨⟨.base a v m.covered m.holds binder (summary v m.input m.covered) ends batch m.stores
    (sources v m.input m.covered), m.typed, m.carried⟩, ⟨m.covered, fun _ _ => rfl, values⟩⟩

/-- `w` is the valuation chosen at the previous visit and `v` the one carried
from it to the edge back. Only these two have to agree on entering values. -/
theorem MeasuredHeader.next (old : MeasuredHeader derive enter h nexts prev last w)
    {row : List RowEntry} {alive : String → Prop} {first : ArrivalAt σ} {initial : SValuation}
    (start : HeaderStart row alive enter w first initial)
    (wf : WF enter) (m : Measured s a prior v) (mem : s ∈ nexts)
    (unchanged : UnwrittenKept σ enter h prev a) (binder : BinderHolds σ h enter a true)
    (next : NextBinder enter h prev a) (took : TookKept enter prev a)
    (summary : ∀ u, prior u → CoversUnder σ s a u → SummaryInputs σ enter s h u a)
    (since : KeepsInputs enter w v)
    (batch : ReadsHeld σ (nextBatchState s h) a
      ((nextBatchState s h).readsFor h.stated ++ (nextBatchState s h).valueReads h.endpoints))
    (sources : ∀ u, prior u → CoversUnder σ s a u →
      ReadSources σ (nextBatchState s h) u a (h.stated.flatMap Stated.readUses)) :
    LoopInput enter h nexts s a v ∧ HeaderStart row alive enter v first initial := by
  obtain ⟨t,u,earlier,keep⟩ := old.earlier
  refine ⟨?_, ⟨start.cover, fun n hn => (start.keeps n hn).trans (since n hn), start.values⟩⟩
  have kept : KeepsInputs enter u v := fun n hn =>
    (keep n hn).trans (since n hn)
  exact ⟨.next t prev a s u v earlier.arrival mem m.covered kept unchanged binder next took
    (summary v m.input m.covered) batch m.stores (sources v m.input m.covered),
    fun p hp => earlier.typed.inherited wf wf (fun _ hx => hx) kept (p := p) hp,
    earlier.carried.inherited wf wf (fun _ hx => hx) kept rfl⟩

/-- Expose the binder cut before asking for the formal contents. -/
theorem LoopInput.prepare (hist : LoopInput enter h nexts s a v)
    (laws : StateLaws σ) (sound : DerivesSound σ derive) (wf : WF enter)
    (every : ∀ t ∈ nexts, t.WellFormed = true) (formed : h.formedIn enter nexts = true)
    (listed : h.keptByNexts enter nexts = true)
    (apart : (headerValues σ derive enter h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derive h enter nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter s h a prior)) :
    ∃ u mid z, HeaderInputs σ enter h a v u ∧ SummaryFrom σ enter s h v u a ∧
      CoversUnder σ (headerSummaries enter h) a u ∧ KeepsHeaderValues σ enter h u mid ∧
      FromHeader enter s h a prior mid ∧ KeepsInputs (headerValues σ derive enter h) mid z ∧
      CoversUnder σ (headerValues σ derive enter h) a mid ∧
      KeepsInputs enter v z ∧
      (ClauseSelections (headerValues σ derive enter h) (HeaderInvariants.clauseNames h) (h.stated.flatMap Stated.readUses)
        (PointValues.SelectedBases (headerValues σ derive enter h) mid) →
        MeasuredHeader derive enter h nexts a (FromHeader enter s h a prior) z) := by
  have arrived : ArrivesAtHeader σ enter h nexts s a v :=
    ⟨laws,wf.wellFormed,every,formed,listed,hist.arrival⟩
  obtain ⟨u,mid,z,inputs,summary,cov,same,fromMid,keep,_,origin,kept,before,raw,finish⟩ :=
    header_measure_inputs sound arrived apart accepted input available hist.typed
  refine ⟨u,mid,z,inputs,summary,cov,same,fromMid,keep,before,kept,?_⟩
  intro bases
  obtain ⟨_,ws,_,wb,ext,wh⟩ := headerExtends σ derive laws enter h nexts wf.wellFormed formed
  have eq := header_carried laws derive enter h (wellFormed_iff.mp ws) (wellFormed_iff.mp wb)
  obtain ⟨a0,v0,_,car,initial,_,start,consts,_⟩ := headerArrival_first hist.arrival
  refine ⟨⟨wellFormed_iff.mp wh,origin,headerArrival_folds hist.arrival,raw,finish bases,?_,
    hist.carried.inherited wf (wellFormed_iff.mp wh) ext.1.1 kept eq⟩,s,v,hist,kept⟩
  exact carriedHold_of_agreement wf.wellFormed wh ext.1.1 (by rw [eq]; exact fun _ hm => hm)
    (fun n hn => (initial n hn).trans (kept n hn)) (by rw [start]; exact fun _ _ _ _ => rfl) consts car

/-- Save the entering versions, with the store against which they were
checked, for the next overlay. Only the incoming versions describe the
current store. -/
theorem LoopInput.withValues (hist : LoopInput enter h nexts s a v)
    (laws : StateLaws σ) (sound : DerivesSound σ derive) (wf : WF enter)
    (every : ∀ t ∈ nexts, t.WellFormed = true) (formed : h.formedIn enter nexts = true)
    (apart : (headerValues σ derive enter h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derive h enter nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter s h a prior))
    {row : List RowEntry} {alive : String → Prop} {initial : SValuation} {first : ArrivalAt σ}
    (kept : h.keptByNexts enter nexts = true)
    (start : HeaderStart row alive enter v first initial)
    (incoming : AtFormals s v (ValueAt σ row alive a.store)) (cuts : HeaderCuts row alive enter s h nexts a v)
    (typed : ClauseSelections (headerValues σ derive enter h) (HeaderInvariants.clauseNames h)
      (h.stated.flatMap Stated.readUses) (HeaderSelection row alive enter (headerValues σ derive enter h) h v)) :
    ∃ z, MeasuredHeader derive enter h nexts a (FromHeader enter s h a prior) z ∧
      HeaderStart row alive enter z first initial ∧ KeepsInputs enter v z ∧
      AtFormals (header σ derive enter h) z (ValueAt σ row alive a.store) := by
  obtain ⟨u,mid,z,inputs,_,_,same,_,batch,binder,keep,finish⟩ :=
    hist.prepare laws sound wf every formed kept apart accepted input available
  have arrived : ArrivesAtHeader σ enter h nexts s a v :=
    ⟨laws,wf.wellFormed,every,formed,kept,hist.arrival⟩
  have values := (header_bases_of_start derive arrived start incoming cuts inputs same).1
  have wb := (headerValues_wf laws derive wf (headerOk_of formed)).2
  have q := (header_wf laws derive wb).1
  have raw := finish fun use hu b y sel hy len => (typed use hu b y sel hy len).bases laws wf.wellFormed formed
    (fun n hn => by rw [same.1]; exact inputs.1 n hn) binder values
  exact ⟨z,raw,⟨start.cover,fun n hn => (start.keeps n hn).trans (keep n hn),start.values⟩,keep,
    values.kept wb.wellFormed raw.raw.wf.wellFormed q.adds.nodes q.roots q.known batch⟩

end Kernel.StateProof
