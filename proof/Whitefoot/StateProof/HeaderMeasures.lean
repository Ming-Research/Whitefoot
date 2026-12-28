import Whitefoot.StateProof.MappedMeasures
import Whitefoot.DescribeProof.MeasureTransfers

/-! # Measures at the first and subsequent visits to a loop header -/

namespace Kernel.StateProof
open Extend Growing HeaderInvariants

variable {σ : StateSetting} {st t : State σ} {p : String × String}

/-- A transfer that introduces no plain measure of a name. -/
def NoDemand (st t : State σ) : Prop := ∀ p, PlainlyRead t p → PlainlyRead st p

namespace NoDemand

theorem refl (s : State σ) : NoDemand s s := fun _ h => h

theorem trans {u : State σ} (h : NoDemand st t) (k : NoDemand t u) : NoDemand st u :=
  fun p hp => h p (k p hp)

theorem same (h : t.facts = st.facts) : NoDemand st t := by
  unfold NoDemand PlainlyRead
  rw [h]
  exact fun _ e => e

theorem types (h : ∀ f ∈ t.facts, f ∈ st.facts ∨ ∃ x ty, f.stated ∈ typeFacts σ x ty) :
    NoDemand st t := by
  rintro p ⟨f,hf,hp,r,hr,hm⟩
  rcases h f hf with old | ⟨_,_,ht⟩
  · exact ⟨f,old,hp,r,hr,hm⟩
  · rw [hr] at ht
    rw [type_no_measure ht] at hm
    cases hm

theorem value (s : State σ) (x : String) (sv : SVal) (ty : σ.Ty) :
    NoDemand s (s.addValue x sv ty) :=
  types fun _ hf => (addValue_facts_mem s x sv ty hf).imp_right fun h => ⟨x,ty,h.2.2.2⟩

theorem alias (s : State σ) (site x : String) (ty : σ.Ty) :
    NoDemand s ((s.alias site x).addTypeFacts site x ty) := by
  apply types
  intro f hf
  rcases addTypeFacts_mem _ _ _ _ hf with h | h
  · rw [alias_facts] at h
    exact .inl h
  · exact .inr ⟨x,ty,h.2.2.2⟩

theorem readVer (s : State σ) (name ver : String) (path : SPath) :
    NoDemand s (s.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  split
  · exact refl _
  · split
    · exact alias _ _ _ _
    · exact value _ _ _ _

theorem readInto (s : State σ) (name root : String) (path : SPath) :
    NoDemand s (s.readInto name root path) := by
  unfold State.readInto
  split
  · split
    · exact readVer _ _ _ _
    · split
      · exact value _ _ _ _
      · exact refl _
  · exact refl _

theorem fact (s : State σ) (id : String) (cond : Cond) (r : Rel) (src : FactSource)
    (empty : r.valueMeasures = []) : NoDemand s (s.addFact id cond (.rel r) src) := by
  unfold State.addFact
  split
  · exact refl _
  · rintro p ⟨f,hf,hp,q,hq,hm⟩
    rcases List.mem_append.mp hf with old | new
    · exact ⟨f,old,hp,q,hq,hm⟩
    · obtain rfl := List.mem_singleton.mp new
      cases hq
      rw [empty] at hm
      cases hm

theorem endpoints (s : State σ) (xs : List String) :
    NoDemand s (s.valuesFor xs (fun _ => none) (some [])).1 := by
  rw [valuesFor_eq]
  let Q := fun r : State σ × ReadMap => NoDemand s r.1 ∧ NoRequest r.2
  suffices ∀ (l : List String) (r : State σ × ReadMap), Q r → Q (l.foldl (nameStep (fun _ => none)) r) from
    (this _ _ ⟨refl _,rfl,fun _ => rfl,fun _ => rfl⟩).1
  intro l r start
  refine foldl_inv Q l ?_ r start
  rintro ⟨st,m⟩ x _ ⟨old,no⟩
  unfold nameStep
  dsimp only
  split
  · split
    · split
      · exact ⟨old,no⟩
      next =>
        generalize he : st.readInto _ _ [] = u
        have hu : NoDemand s u := by rw [← he]; exact old.trans (readInto _ _ _ _)
        generalize u.canon _ = ref
        let m' := {m with name := fun y => if y == x then some ref else m.name y}
        have nr : NoRequest m' := ⟨no.requests,no.deref,no.entryDeref⟩
        have stay : ∀ z, Idle u z → Q z := fun z i => ⟨by rw [i.state]; exact hu, i.noRequest⟩
        cases u.singleTarget ref with
        | none => exact stay _ (mapAlternatives_idle nr x ref _)
        | some target =>
          dsimp only
          cases u.rootVer target.root with
          | none => exact ⟨hu,nr⟩
          | some tv => exact stay _ (mapSelections_idle nr x ref target _ true)
    · exact ⟨old,no⟩
  · exact ⟨old,no⟩

theorem binder (s : State σ) (derive : State σ → Obligation → Bool) (h : HeaderInfo) :
    NoDemand (headerSummaries s h) (headerValues σ derive s h) := by
  unfold headerValues
  dsimp only
  cases h.counted with
  | none => exact refl _
  | some b =>
    dsimp only
    have old := endpoints (headerSummaries s h) [b.lower,b.upper]
    generalize (headerSummaries s h).valuesFor [b.lower,b.upper] (fun _ => none) (some []) = pair at old ⊢
    obtain ⟨u,m⟩ := pair
    dsimp only at old ⊢
    split
    · next lo hi =>
      split
      · next ty _ =>
        have step := old.trans (value u b.value .own ty)
        let z := ((u.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver
        have node : NoDemand (headerSummaries s h)
            {z with names := (b.name,b.root) :: z.names.filter (·.1 != b.name)} :=
          step.trans (same (addNode_facts _ b.ver (.ver (.value b.value)) ty))
        split
        · refine (node.trans (fact _ _ _ _ _ ?_)).trans (fact _ _ _ _ _ ?_) <;>
            unfold State.termOf <;> split <;> rfl
        · refine node.trans (fact _ _ _ _ _ ?_)
          unfold State.termOf
          split <;> rfl
      · exact old
    · exact old
end NoDemand

/-- On a back edge the universal premise of SymRun.headerNext applies to
the previous raw header and the actual incoming witness. Only the entering
state is shared across iterations. -/
theorem header_next_measures {enter incoming : State σ} {h : HeaderInfo}
    {derive : State σ → Obligation → Bool} {prev a : ArrivalAt σ}
    {last out : SValuation → Prop} {u v : SValuation}
    (prior : last u) (covered : CoversUnder σ (header σ derive enter h) prev u)
    (typed : MeasuresTyped σ enter u)
    (input : out v) (after : CoversUnder σ incoming a v)
    (step : ∀ w, out w → CoversUnder σ incoming a w →
      SummaryInputs σ enter incoming h w a ∧
      ∀ z, last z → CoversUnder σ (header σ derive enter h) prev z → KeepsInputs enter z w) :
    SummaryInputs σ enter incoming h v a ∧ MeasuresTyped σ enter v := by
  obtain ⟨summary,keep⟩ := step v input after
  refine ⟨summary, ?_⟩
  intro pair hp n hn name c value
  rw [← keep u prior covered n hn] at value
  exact typed pair hp n hn name c value

/-- Keep the summary and binder witnesses available at the exact valuation
where the completed version proof supplies SingleBases. The entering
demands remain available for the next iteration at the raw witness. -/
theorem header_measure_inputs {st s : State σ} {h : HeaderInfo} {nexts : List (State σ)} {prior : SValuation → Prop}
    {derive : State σ → Obligation → Bool} {a : ArrivalAt σ} {v : SValuation}
    (sound : DerivesSound σ derive) (arrived : ArrivesAtHeader σ st h nexts s a v)
    (apart : (headerValues σ derive st h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derive h st nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derive st h) a h.stated (FromHeader st s h a prior))
    (typed : MeasuresTyped σ st v) :
    ∃ u mid w, HeaderInputs σ st h a v u ∧ SummaryFrom σ st s h v u a ∧
      CoversUnder σ (headerSummaries st h) a u ∧ KeepsHeaderValues σ st h u mid ∧
      FromHeader st s h a prior mid ∧ KeepsInputs (headerValues σ derive st h) mid w ∧
      MeasuresTyped σ st w ∧ FromHeader st s h a prior w ∧ KeepsInputs st v w ∧
      CoversUnder σ (headerValues σ derive st h) a mid ∧
      CoversUnder σ (header σ derive st h) a w ∧
      (PointValues.SingleBases (headerValues σ derive st h) mid → MeasuresTyped σ (header σ derive st h) w) := by
  obtain ⟨u,w,origin,raw,summary,latest,inputs,fromSummary,mid,before,earlier,same,keep,batch,_⟩ :=
    header_inputs sound arrived apart accepted input available
  have kept : KeepsInputs st v w := by
    intro n hn
    rw [latest.1]
    exact inputs.1 n hn
  have entering : MeasuresTyped σ st w := by
    intro p hp n hn name c value
    rw [← kept n hn] at value
    exact typed p hp n hn name c value
  refine ⟨u,mid,w,inputs,fromSummary,summary,same,earlier,keep,entering,origin,kept,before,raw,?_⟩
  intro bases
  obtain ⟨laws,wf,_,formed,_⟩ := id arrived
  have ws := wellFormed_iff.mp wf
  have made := headerSummaries_made laws ws (headerOk_of formed)
  obtain ⟨adds,wt⟩ := headerValues_wf laws derive ws (headerOk_of formed)
  have no : NoDemand st (headerSummaries st h) := by
    apply NoDemand.types
    intro f hf
    rcases (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).facts f hf with
      old | ⟨r,_,ty,_,_,_,_,_,fact⟩
    · exact .inl old
    · exact .inr ⟨_,ty,fact⟩
  let t := headerValues σ derive st h
  have previous : MeasuresTyped σ t mid := by
    intro p hp
    apply typed.inherited ws wt (made.rooted.adds.trans adds).nodes (p := p) _
      (no p (NoDemand.binder st derive h p hp))
    intro n hn
    rw [same.1]
    exact inputs.1 n hn
  let pair := t.valuesFor (clauseNames h) (fun _ => none) (some (h.stated.flatMap Stated.readUses))
  have inv := valuesFor_inv laws wt (clauseNames h) (fun _ => none) (some (h.stated.flatMap Stated.readUses))
  have fresh := fun n (hn : n ∈ t.nodes) =>
    batch_fresh (pointFrame σ t mid a) inv.new (has_of_mem hn)
  obtain ⟨cov,own⟩ := prepare_inputs pair.2 before fresh
  have src := Piece11.readSources_supply _ fresh (fun _ hu => hu) (available.2 mid earlier before)
  subst w
  have ev : PointReads.EntryVers t (fun _ => none) := fun _ _ eq => by cases eq
  obtain ⟨base,uses⟩ := point_measures laws wt ev cov (invariants_hold sound arrived apart accepted before).1
    src (t := pair.1) (m := pair.2) rfl own (singleBases_kept bases keep) previous keep
  have done := uses.clauses laws (fun i => s!"{h.name} invariant {i}") h.stated .header
    (fun c hc => by
      obtain ⟨ctx,k,form⟩ := available.1 c hc
      exact ⟨ctx,k,.inl form⟩)
    (fun c hc _ hu => List.mem_flatMap.mpr ⟨c,hc,hu⟩) pair.1 ⟨rfl,base⟩
  unfold header
  dsimp only
  rw [ite_eq_left (List.all_eq_true.2 (batch_derived accepted _ List.mem_cons_self))]
  exact done.2

theorem header_measures {st s : State σ} {h : HeaderInfo} {nexts : List (State σ)} {prior : SValuation → Prop}
    {derive : State σ → Obligation → Bool} {a : ArrivalAt σ} {v : SValuation}
    (sound : DerivesSound σ derive) (arrived : ArrivesAtHeader σ st h nexts s a v)
    (apart : (headerValues σ derive st h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true)
    (accepted : headerRejection derive h st nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derive st h) a h.stated (FromHeader st s h a prior))
    (typed : MeasuresTyped σ st v) :
    ∃ mid w, FromHeader st s h a prior w ∧ KeepsInputs st v w ∧
      CoversUnder σ (headerValues σ derive st h) a mid ∧
      CoversUnder σ (header σ derive st h) a w ∧
      (PointValues.SingleBases (headerValues σ derive st h) mid → MeasuresTyped σ (header σ derive st h) w) := by
  obtain ⟨_,mid,w,_,_,_,_,_,_,_,result⟩ :=
    header_measure_inputs sound arrived apart accepted input available typed
  exact ⟨mid,w,result⟩

end Kernel.StateProof
