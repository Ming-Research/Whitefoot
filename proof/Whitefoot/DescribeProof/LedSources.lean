import Whitefoot.DescribeProof.LedOrigins

/-!
# Recovering the offset checks of all remaining uses (#2191)

The producer may occur anywhere in the symbolic transfer. If an offset
already has a value, freshness puts its producer in the taken prefix.
Readability comes from the future use, at the end of its own prefix.
-/

namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents FormsProof StateProof StateProof.Extend

variable {σ : StateSetting} {f : SourceFn} {st : State σ} {v : SValuation}
  {done uses rest : List (Act σ)}

/-- A fact about the source actions only. The path of a run formation
is included, but its endpoints are not steps of the path. -/
def PathSources (f : SourceFn) (acts : List (Act σ)) : Prop :=
  ∀ act ∈ acts, ∀ r path, act.place? = some ⟨.root r, path⟩ →
    ∀ y ∈ f.params, r = referentName y → (path ≠ [] → ∃ x, Points f x r) ∧
    ∀ i ∈ path.subscripts, Supplied acts i ∧ OffsetName i

theorem PathInputs.of_sources (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed (done ++ uses ++ rest) = true)
    {F : KnownReferents.Fixes} (walk : KnownReferents.Walks F (done ++ uses ++ rest))
    (sources : PathSources f (done ++ uses ++ rest))
    (params : ∀ r d, (st.applyAll done).formal? r = some d → d.parameter ∈ f.params ∧ r = referentName d.parameter)
    (typed : OffsetsTyped σ (st.applyAll done) v uses) :
    PathInputs f st done uses v := by
  have inside : ∀ act ∈ uses, act ∈ done ++ uses ++ rest :=
    fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)
  constructor
  · intro act mem r path place steps d formal
    obtain ⟨param, root⟩ := params r d formal
    exact (sources act (inside act mem) r path place _ param root).1 steps
  · intro future act tail split r path place d formal i sub x mem
    obtain ⟨param, root⟩ := params r d formal
    have used : act ∈ uses := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
    have before : x ∈ uses := by rw [split]; exact List.mem_append_left _ mem
    exact no_offset_write walk ((sources act (inside act used) r path place _ param root).2 i sub).2 x (inside x before)
  intro act mem r path tail place indexed d formal i sub
  obtain ⟨param, root⟩ := params r d formal
  have full : i ∈ SPath.subscripts (path ++ tail) := by
    unfold SPath.subscripts
    rw [List.filterMap_append]
    exact List.mem_append_left _ sub
  obtain ⟨supplied, _⟩ := (sources act (inside act mem) r _ place _ param root).2 i full
  obtain ⟨z, value⟩ := indexed i sub
  rw [List.append_assoc] at supplied formed
  have past := supplied.before laws well formed value
  have ready := formed
  rw [actsFormed_append, Bool.and_eq_true] at ready
  obtain ⟨future, later, split⟩ := List.append_of_mem mem
  rw [split, List.append_assoc future, List.cons_append, ← List.append_assoc done future,
    actsFormed_append, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at formed
  have read := (past.made laws well ready.1).read laws well formed.1
    (List.all_eq_true.1 (direct_reads formed.2.1 place) i full)
  exact ⟨read, typed act mem r _ place (by rw [formal]; rfl) i full z value⟩

end Kernel.LedAlike
