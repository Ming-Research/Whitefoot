module

public import Whitefoot.DescribeProof.ReferentVersions.Values
public import Whitefoot.StateProof.Untouched

/-!
# Parameter contents across a change by another strand (#2199)

Settling compares the store only for valuations covering the earlier
arrival. Use one such valuation to identify the covered places, then
recover coverage for the valuation presented at the later cut.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {row : List RowEntry} {alive : String → Prop}

theorem values_untouched (before : AtFormals st v (ValueAt σ row alive a.store))
    (kept : Untouched σ st v a b) : AtFormals st v (ValueAt σ row alive b.store) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, entry, cap, value⟩ := before r d formal
  refine ⟨ver, ty, h, root, entry, cap, value.kept ?_⟩
  have same : captureContents a.store h = captureContents b.store h := by
    refine captureContents_agree h fun z mem => sameHeld_eq (List.all_eq_true.mp kept.1 z ?_)
    unfold coverPlaces
    exact List.mem_flatMap.mpr ⟨(r, ver), mem_of_lookup _ root, by simp [formal, cap, mem]⟩
  intro e _ _ _ q z cut
  rw [← agrees_entry b.store e h q z cut, ← same, agrees_entry a.store e h q z cut]

private theorem capture_eq (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r ver : String} {d : FormalReads} (mem : (r, ver) ∈ st.roots)
    (formal : st.formal? r = some d) (param : ParameterRoot st d) :
    contentIn (evalAll σ v st) d.capture = a.capture d := by
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
  obtain ⟨⟨_, binding⟩, plain⟩ := param
  exact parts.capture.trans (parts.parameter.symm.trans
    (Iterations.entry_held cover binding plain (Iterations.has_of_content parts.parameter)))

theorem cover_places_eq (laws : StateLaws σ) (first : CoversUnder σ st a u)
    (last : CoversUnder σ st b v) (entry : b.entry = a.entry) (place : b.place = a.place)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d) :
    coverPlaces σ st v b = coverPlaces σ st u a := by
  unfold coverPlaces
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨r, ver⟩ mem
  dsimp only
  cases formal : st.formal? r with
  | none => rw [place]
  | some d =>
    have param := params r d formal
    simp only [capture_eq laws first mem formal param, capture_eq laws last mem formal param,
      ArrivalAt.capture, place, entry]

theorem covered_before (laws : StateLaws σ) (well : st.WellFormed = true)
    (first : CoversUnder σ st a u) (last : CoversUnder σ st b v)
    (entry : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (kept : Untouched σ st u a b) : CoversUnder σ st a v := by
  have same := cover_places_eq laws first last entry place params
  obtain ⟨vt, vp, chooses, roots, facts⟩ := last
  refine ⟨vt.trans took, vp.trans place, chooses, ?_, ?_⟩
  · intro r mem
    obtain ⟨p, at_, agree⟩ := roots r mem
    refine ⟨p, by rw [← place]; exact at_, ?_⟩
    rw [← entry]
    refine rootAgreement_untouched mem at_ ?_ agree
    intro z hz
    rw [same] at hz
    exact (sameHeld_eq (List.all_eq_true.mp kept.1 z hz)).symm
  · exact factsHold_of_agreement well (fun _ _ => rfl) (fun _ _ h => h)
      (by rw [entry]; exact fun _ _ _ _ => rfl) (fun x ty k h => (kept.2 x ty k h).symm) facts

theorem values_settled {C P : Type} [BEq P] [SymCode C P σ] {c : C}
    {derives : State σ → Obligation → Bool} {p : P} {inputs : SValuation → Prop}
    (laws : StateLaws σ) (well : st.WellFormed = true) (state : stateAt c derives p = some st)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (settled : Settles c derives p inputs a b) (took : b.took = a.took)
    (witness : ∃ u, inputs u ∧ CoversUnder σ st a u)
    (before : ∀ u, inputs u → CoversUnder σ st a u → AtFormals st u (ValueAt σ row alive a.store))
    (given : inputs v) (last : CoversUnder σ st b v) :
    AtFormals st v (ValueAt σ row alive b.store) := by
  obtain ⟨u, hu, first⟩ := witness
  have old := covered_before laws well first last settled.1 settled.2.1 took params
    (settled.2.2 st state u hu first)
  exact values_untouched (before v given old) (settled.2.2 st state v given old)

end Kernel.ReferentVersions
