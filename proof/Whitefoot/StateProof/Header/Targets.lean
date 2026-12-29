import Whitefoot.HeaderPaths
import Whitefoot.StateProof.Header.SummaryInputs
import Whitefoot.StateProof.Identities

/-! # The reference carried to this visit of a loop header (REF-1, STATE-5) -/

namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.Iterations

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a0 a : ArrivalAt σ} {v0 v w w₀ : SValuation} {r : String} {ls : List HeaderLoc}

/-- Recover the entering or continuing input of this arrival. The source
judgment of the edge supplies the cover check of the input. -/
theorem arrived (ha : ArrivesAtHeader σ E h nexts I a v) (hd : h.describesInput I = true) :
    ∃ a0 v0, Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)) := by
  obtain ⟨laws, wf, next, formed, arr⟩ := ha
  have parts := headerParts_of laws formed
  obtain ⟨first, u, F⟩ := fromFirst (fun e he x hx => (parts.params e he x hx).1) arr
  refine ⟨first, u, laws, wf, formed, sharesRoots_of wf next parts arr, ?_, headerArrival_covers arr, F, hd, rfl⟩
  intro x ev ty root type
  rcases headerArrival_source arr with rfl | mem
  · exact ⟨ev, root, type⟩
  · obtain ⟨ver, ty1, ty2, h1, h2, h3, same⟩ :=
      (headerFormed_of formed).incoming _ mem x ev (mem_of_lookup _ root)
    obtain rfl := Option.some.inj (type.symm.trans h2)
    exact ⟨ver, h1, by rw [h3, laws.same_ty _ _ same]⟩

/-- The same published valuation works for all holders. -/
theorem covered (ha : ArrivesAtHeader σ E h nexts I a v) (A : Arrived E I h nexts a0 a v0 v w₀)
    (K : InputSelects I a v) (led : HeaderLed σ E I h v a) (named : HeaderPlaced σ E I h v a) :
    CoversUnder σ (headerSummaries E h) a w₀ ∧ HeaderInputs σ E h a v w₀ ∧ SummaryFrom σ E I h v w₀ a := by
  obtain ⟨inputs, from_, evidence⟩ :=
    summaryEvidence_at headerExtends ha _ (summaryHolds_atArrival A K led named)
  rw [A.values]
  exact ⟨summaryCoverage headerExtends headerIterationsKept ha inputs evidence, inputs, from_⟩

/-- The live choice depends on the incoming root, even when two parameters
point at the same storage. Other recorded values of w need not be those of w₀. -/
theorem sameSelection (A : Arrived E I h nexts a0 a v0 v w₀)
    (from_ : SummaryFrom σ E I h v w a) (hr : (r, ls) ∈ h.summaries) :
    let S := headerSummaries E h
    let ts := S.targetsOf S.nodes.length (h.summaryName r)
    ts.filter (RefTarget.selected w (evalAll σ w S)) =
      ts.filter (RefTarget.selected w₀ (evalAll σ w₀ S)) := by
  dsimp only
  rw [A.summary_targets hr]
  obtain ⟨ty, hty⟩ := (A.ok.typed r ls hr).1
  apply List.filter_congr
  intro t ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
  have hx : h.choiceName r l.root ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  rw [Arrived.target_selected, Arrived.target_selected, A.choice_content hr hl hty,
    own_content A.wfS w ((summariesShape A.ok).choices r ls hr _ hx ty hty),
    from_.2 r ls hr _ hx, withSummaries_choice A.ok.apart hr hl]

/-- An ended reference in a listed summary is still stored, but selects nothing. -/
theorem ended (A : Arrived E I h nexts a0 a v0 v w₀) (from_ : SummaryFrom σ E I h v w a)
    (hr : (r, ls) ∈ h.summaries) {p : Place} (hp : a.place r = some p)
    (invalid : σ.refValid a.history p.root = false) :
    let S := headerSummaries E h
    (∃ x, a.store.get? p = some x ∧ contentIn (evalAll σ w S) (h.summaryName r) = some x) ∧
      (S.targetsOf S.nodes.length (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w S)) = [] := by
  obtain ⟨q, x, hq, hx, hc⟩ := summary_stored from_.1 hr
  obtain rfl := Option.some.inj (hq.symm.trans hp)
  refine ⟨⟨x, hx, hc⟩, ?_⟩
  dsimp only
  rw [sameSelection A from_ hr, A.summary_targets hr]
  obtain ⟨ty, hty⟩ := (A.ok.typed r ls hr).1
  refine List.filter_eq_nil_iff.2 fun t ht => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
  rw [Arrived.target_selected, A.choice_content hr hl hty, hp]
  simp [invalid]

end Kernel.HeaderPaths
