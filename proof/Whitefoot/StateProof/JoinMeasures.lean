module

public import Whitefoot.StateProof.WholeMeasures
public import Whitefoot.StateProof.JoinParts
public import Whitefoot.StateProof.Identities
public import Whitefoot.StateProof.SourceMeasures
public import Whitefoot.DescribeProof.Expressions.ObservedMeasures

/-! # The input taken at a join, before measure closure -/

@[expose] public section


namespace Kernel.StateProof

open Extend Growing JoinStages JoinCovered

variable {σ : StateSetting} {st first fork J : State σ} {inputs : List (State σ)}
  {v w : SValuation} {i k : Nat} {j : String} {a : ArrivalAt σ}

/-- The union of nodes is larger than the set of versions the execution
passes. The latter suffice, including the elements of projected ranges. -/
theorem JoinCovered.Take.versions (h : Take j fork inputs i k st first J w)
    (keep : KeepsInputs st v w) {root : String} (typed : VersionTyped st v root) : VersionTyped J w root := by
  intro ver ty found type
  obtain ⟨e, old, eq, value⟩ := h.passed (rv := (root, ver)) (mem_of_lookup _ found)
  have ht := eq.symm.trans type
  have known := formal_same (h.wf st h.mem) h.jwf h.known root
  obtain ⟨n, hn, name⟩ := node_of_has (has_of_tyOf ht)
  have kept := keep n hn
  rw [name] at kept
  have same : contentIn (evalAll σ w J) ver = contentIn (evalAll σ v st) e := value.trans kept.symm
  unfold contentValue
  rw [same, projectionOf_congr known]
  exact typed e ty old ht

theorem VersionTyped.quiet {root : String} (typed : VersionTyped st v root) (wf : WF st) (next : WF J)
    (q : Quiet st J) : VersionTyped J v root := by
  intro ver ty found type
  rw [q.rootVer] at found
  have has := has_of_isVer (wf_rootVer wf.wellFormed (root, ver) (mem_of_lookup _ found))
  rw [tyOf_cases wf.wellFormed next.wellFormed q.adds.nodes (.inl has)] at type
  unfold contentValue
  rw [content_cases v wf.wellFormed next.wellFormed q.adds.nodes (.inl has), q.projectionOf]
  exact typed ver ty found type

namespace NoDemand

theorem measureRead (cells : SourceCells σ) (s : State σ) (name x m : String) :
    NoDemand s (s.measureRead name x m false) := by
  unfold State.measureRead
  dsimp only
  split
  · refine foldl_inv (NoDemand s) _ ?_ _ (value _ _ _ _)
    rintro t ⟨r,i⟩ mem old
    exact old.trans (fact _ _ _ _ _ (cells.measures _ _ _ _ r (mem_of_mem_zipIdx mem)))
  · exact refl _

/-- Placing a value, run length or measure makes only type and cell facts.
Bounds over the resulting names are a separate stage. -/
theorem placed (cells : SourceCells σ) (j : String) (fork : State σ)
    (remaining : List (Nat × State σ)) (joined : List (String × String)) (s : State σ) :
    NoDemand s (joinPlaces j fork remaining joined s).1 := by
  unfold joinPlaces
  refine foldl_inv (fun acc : JoinPlaced σ => NoDemand s acc.1) _ ?_ _ (refl _)
  intro acc rv _ old
  rcases joinPlace_cases j fork remaining acc rv with eq | ⟨ty, eq⟩
  · rw [eq]
    exact old
  rw [eq]
  have bind : NoDemand s (bindingPlace j fork remaining acc rv.1 ty).1 := by
    rcases bindingPlace_cases j fork remaining acc rv.1 ty with e | ⟨_, e⟩
    · rw [e]
      exact old
    rw [e]
    exact old.trans (readInto _ _ _ _)
  refine foldl_inv (fun a : JoinPlaced σ => NoDemand s a.1) _ ?_ _ ?_
  · intro a pm _ prev
    rcases measurePlace_cases j fork remaining rv.1 a pm with e | ⟨_, _, _, _, _, e⟩
    · rw [e]
      exact prev
    rw [e]
    exact (prev.trans (readInto _ _ _ _)).trans (measureRead cells _ _ _ _)
  · rcases lengthPlace_cases j fork remaining rv.1 (bindingPlace j fork remaining acc rv.1 ty)
      with e | ⟨_, _, _, _, _, e⟩
    · rw [e]
      exact bind
    rw [e]
    exact (bind.trans (readInto _ _ _ _)).trans (value _ _ _ _)

end NoDemand

open BoundReads

/-- A later join may reuse a carried relation as a source of state forms. -/
def CarriedTyped (s : State σ) (v : SValuation) : Prop :=
  ∀ c ∈ s.carried, ∀ p ∈ c.rel.valueMeasures, TypedName s v p.1

theorem CarriedTyped.inherited (typed : CarriedTyped st v) (hs : WF st) (ht : WF J)
    (sub : ∀ n ∈ st.nodes, n ∈ J.nodes) (keep : KeepsInputs st v w)
    (same : J.carried = st.carried) : CarriedTyped J w := by
  intro c hc p hp
  rw [same] at hc
  exact TypedName.inherited hs ht sub keep (r := c.rel) (Bounds.carried_reads hs.wellFormed hc)
    hp (typed c hc p hp)

/-- Common facts and carried forms have an instance on the selected arm.
Guarded occurrences from the other arms cannot introduce plain reads. -/
theorem JoinCovered.Take.placedDemand (h : Take j fork inputs i k st first J w)
    (cells : SourceCells σ) (formed : joinFormed j fork inputs = true) :
    ∀ p, Demand (placesOf j fork inputs first).1 p → Demand st p := by
  rintro p (read | ⟨c,hc,hm⟩)
  · have before : PlainlyRead (versionsOf j fork inputs first) p :=
      NoDemand.placed cells j fork (joinRemaining σ inputs)
        (declaredOrder first (joinedRoots (liveInputs σ inputs) first)) _ p read
    obtain ⟨f,hf,plain,rel⟩ := NoDemand.same h.made.facts p before
    exact .inl ⟨f,h.plainBase hf plain,plain,rel⟩
  have G : Bounds.Grown (versionsOf j fork inputs first) (placesOf j fork inputs first).1 :=
    Bounds.grown_placed (Bounds.grown_joinPlace j fork (joinRemaining σ inputs))
      (declaredOrder first (joinedRoots (liveInputs σ inputs) first)) (versionsOf j fork inputs first, [], [])
  rw [G.carried, h.made.carried] at hc
  obtain ⟨mem,all⟩ := List.mem_filter.mp hc
  have hit := List.all_eq_true.1 all (i, st) (mem_joinInputs.2 h.input)
  cases hf : st.carried.find? (·.id == c.id) with
  | none =>
    obtain ⟨d,hd,eq⟩ := List.any_eq_true.1 hit
    exact absurd eq (List.find?_eq_none.1 hf d hd)
  | some d =>
    have eq := (Bounds.formed_of h.laws formed).carried first h.firstMem st h.mem c mem d hf
    exact .inr ⟨d,List.mem_of_find?_eq_some hf,by rw [eq]; exact hm⟩

def joinArrival (a : ArrivalAt σ) (j : String) (i : Nat) : ArrivalAt σ :=
  { a with took := fun x => if x == j then some i else a.took x }

/-- Prepare fresh constant keys before they enter the union. The same
valuation then witnesses both the selected input and the raw join. -/
theorem join_input (laws : StateLaws σ) (formed : joinFormed j fork inputs = true)
    (wfs : ∀ s ∈ inputs, s.WellFormed = true) (input : inputs[i]? = some st)
    (fresh : st.namesJoin j = false) (facts : fork.facts ⊆ st.facts) (forms : fork.carried ⊆ st.carried)
    (cov : CoversUnder σ st a v) (car : CarriedHold σ st v a.entry a.store a.history)
    (constants : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history))
    (cells : SourceCells σ) (theory : σ.theorySup = ObligationProblem.sup σ.toRelSetting)
    (typed : MeasuresTyped σ st v) (ct : CarriedTyped st v) :
    let u := v.atJoin st a j i
    let raw := join σ j fork inputs
    KeepsInputs st v u ∧ CoversUnder σ raw (joinArrival a j i) u ∧
      CarriedHold σ raw u a.entry a.store a.history ∧ (∀ r, VersionTyped st v r → VersionTyped raw u r) ∧
      MeasuresTyped σ raw u ∧ CarriedTyped raw u ∧
      ∃ k first, Take j fork inputs i k st first (joinWhole σ j fork inputs) u := by
  let b := joinArrival a j i
  let u := v.atJoin st a j i
  have took : b.took j = some i := by simp [b, joinArrival]
  have pre : CoversUnder σ st b u := by
    have c := coversUnder_retook (a := a) (a' := b) j fresh rfl rfl rfl rfl
      (fun x ne => by simp [b, joinArrival, ne]) (coversUnder_prepareConstants cov)
    rw [took] at c
    exact c
  have same : evalAll σ u st = evalAll σ v st :=
    (foldMemo_retook (v.prepareConstants st a) j (some i) st.tyOf st.nodes (namesJoin_parts fresh).2.2).trans
      (evalAll_prepareConstants v st a)
  have kept := Identities.keeps_atJoin fresh v a i
  have carried : CarriedHold σ st u b.entry b.store b.history := by
    unfold CarriedHold
    rw [same]
    exact car
  have folded : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ u st) b.entry b.store b.history) := by
    rw [same]
    exact constants
  obtain ⟨covered, holds, _⟩ := Parts.parts_cover laws formed wfs input took pre facts forms carried folded
  have possible := basis_kept laws (wfs st (List.mem_of_getElem? input)) pre folded
  have rem := mem_joinRemaining.2 ⟨input, possible⟩
  have live := liveInputs_remaining rem
  have parts := joinFormed_parts formed
  obtain ⟨wf, ext⟩ := wholeExtends σ laws j fork inputs formed wfs
  obtain ⟨k, first, hm, stages⟩ := join_stages (j := j) (fork := fork) parts.nonempty
  obtain ⟨_, grows, named, _⟩ := join_grows_at stages
  have head := mem_joinRemaining.1 (by rw [← live]; exact hm)
  have take : Take j fork inputs i k st first (joinWhole σ j fork inputs) u :=
    { laws := laws, formed := parts, wf := wfs, input := input, took := by rw [pre.1]; exact took
      taken := by rw [live]; exact rem
      live := hm, jwf := wf, sub := (ext i st input (.inl possible)).1
      firstSub := (ext k first head.1 (.inl head.2)).1, grows := grows, named := named }
  have whole := wellFormed_iff.mp wf
  have q := join_parts_wf laws whole
  have source := wellFormed_iff.mp (wfs st take.mem)
  have support : ∀ p, Demand (joinWhole σ j fork inputs) p → Demand st p := by
    rw [stages]
    split
    · exact take.placedDemand cells formed
    exact bounds_supported theory facts forms rem _ _ _ _ (take.placedDemand cells formed)
  have names : ∀ p, Demand (joinWhole σ j fork inputs) p →
      TypedName (joinWhole σ j fork inputs) u p.1 := by
    intro p hp
    rcases support p hp with plain | ⟨c,hc,read⟩
    · exact typed.inherited source whole take.sub kept plain
    exact TypedName.inherited source whole take.sub kept (r := c.rel)
      (Bounds.carried_reads source.wellFormed hc) read (ct c hc p read)
  have next : CarriedTyped (joinWhole σ j fork inputs) u :=
    fun c hc p hp => names p (.inr ⟨c,hc,hp⟩)
  have pretyped : MeasuresTyped σ st u :=
    fun p hp => typed.inherited source source (fun _ h => h) kept (p := p) hp
  refine ⟨kept, covered, holds, (fun _ versions => (take.versions kept versions).quiet whole q.2 q.1), ?_,
    next.inherited whole q.2 q.1.adds.nodes (fun _ _ => rfl) q.1.carried, k, first, take⟩
  exact parts_typed (fork := fork) laws theory source pretyped take.took rem
    (joinedVers j (joinWhole σ j fork inputs)) _ whole take.sub
    (fun _ h => Parts.joinedVers_mem h) (fun p hp => names p (.inl hp))

end Kernel.StateProof
