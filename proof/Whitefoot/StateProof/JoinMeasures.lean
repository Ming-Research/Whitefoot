import Whitefoot.StateProof.JoinParts
import Whitefoot.StateProof.Identities
import Whitefoot.StateProof.MappedMeasures
import Whitefoot.DescribeProof.Expressions.ObservedMeasures

/-! # The input taken at a join, before measure closure -/

namespace Kernel.StateProof

open Extend Growing JoinStages JoinCovered

variable {σ : StateSetting} {st first fork J : State σ} {inputs : List (State σ)}
  {v w : SValuation} {i k : Nat} {j : String} {a : ArrivalAt σ}

/-- The union of nodes is larger than the set of versions the execution
passes. The latter suffice, including the elements of projected ranges. -/
theorem JoinCovered.Take.versions (h : Take j fork inputs i k st first J w)
    (keep : KeepsInputs st v w) (typed : VersionsTyped st v) : VersionsTyped J w := by
  intro root ver ty found type
  obtain ⟨e, old, eq, value⟩ := h.passed (rv := (root, ver)) (mem_of_lookup _ found)
  have ht := eq.symm.trans type
  have known := formal_same (h.wf st h.mem) h.jwf h.known root
  obtain ⟨n, hn, name⟩ := node_of_has (has_of_tyOf ht)
  have kept := keep n hn
  rw [name] at kept
  have same : contentIn (evalAll σ w J) ver = contentIn (evalAll σ v st) e := value.trans kept.symm
  unfold contentValue
  rw [same, projectionOf_congr known]
  exact typed root e ty old ht

theorem VersionsTyped.quiet (typed : VersionsTyped st v) (wf : WF st) (next : WF J)
    (q : Quiet st J) : VersionsTyped J v := by
  intro root ver ty found type
  rw [q.rootVer] at found
  have has := has_of_isVer (wf_rootVer wf.wellFormed (root, ver) (mem_of_lookup _ found))
  rw [tyOf_cases wf.wellFormed next.wellFormed q.adds.nodes (.inl has)] at type
  unfold contentValue
  rw [content_cases v wf.wellFormed next.wellFormed q.adds.nodes (.inl has), q.projectionOf]
  exact typed root ver ty found type

/-- Neither a conditional fact of the other arm nor a routed one can
supply a plain demand. Common facts already had their typed source. -/
theorem JoinCovered.Take.baseMeasure (h : Take j fork inputs i k st first J w)
    (keep : KeepsInputs st v w) (typed : MeasuresTyped σ st v)
    {p : String × String} (read : PlainlyRead (baseOf j fork inputs first) p) :
    TypedName J w p.1 := by
  obtain ⟨f, hf, plain, rel⟩ := read
  exact typed.inherited (wellFormed_iff.mp (h.wf st h.mem)) (wellFormed_iff.mp h.jwf)
    h.sub keep (p := p) ⟨f, h.plainBase hf plain, plain, rel⟩

def joinArrival (a : ArrivalAt σ) (j : String) (i : Nat) : ArrivalAt σ :=
  { a with took := fun x => if x == j then some i else a.took x }

/-- Prepare fresh constant keys before they enter the union. The same
valuation then witnesses both the selected input and the raw join. -/
theorem join_input (laws : StateLaws σ) (formed : joinFormed j fork inputs = true)
    (wfs : ∀ s ∈ inputs, s.WellFormed = true) (input : inputs[i]? = some st)
    (fresh : st.namesJoin j = false) (facts : fork.facts ⊆ st.facts) (forms : fork.carried ⊆ st.carried)
    (cov : CoversUnder σ st a v) (car : CarriedHold σ st v a.entry a.store a.history)
    (constants : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history))
    (versions : VersionsTyped st v) :
    let u := v.atJoin st a j i
    let raw := join σ j fork inputs
    KeepsInputs st v u ∧ CoversUnder σ raw (joinArrival a j i) u ∧
      CarriedHold σ raw u a.entry a.store a.history ∧ VersionsTyped raw u ∧
      ∃ k first, Take j fork inputs i k st first (joinWhole σ j fork inputs) u := by
  let b := joinArrival a j i
  let u := v.atJoin st a j i
  have took : b.took j = some i := by simp [b, joinArrival]
  have pre : CoversUnder σ st b u := by
    have c := coversUnder_retook (a' := b) j fresh rfl rfl rfl rfl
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
  obtain ⟨k, first, hm, _, grows, named, _⟩ := join_grows (j := j) (fork := fork) parts.nonempty
  have head := mem_joinRemaining.1 (by rw [← live]; exact hm)
  have take : Take j fork inputs i k st first (joinWhole σ j fork inputs) u :=
    { laws := laws, formed := parts, wf := wfs, input := input, took := by rw [pre.1]; exact took
      taken := by rw [live]; exact rem
      live := hm, jwf := wf, sub := (ext i st input (.inl possible)).1
      firstSub := (ext k first head.1 (.inl head.2)).1, grows := grows, named := named }
  have whole := wellFormed_iff.mp wf
  have q := join_parts_wf laws whole
  exact ⟨kept, covered, holds, (take.versions kept versions).quiet whole q.2 q.1, k, first, take⟩

end Kernel.StateProof
