import Whitefoot.DescribeProof.LedProduced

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
    (typed : ∀ i, Supplied done i → ∀ z, offsetAt (st.applyAll done) v i = some z →
      (st.applyAll done).readsVal i = true → ValueTyped (st.applyAll done) v i) :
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
  refine ⟨read, typed i past z value ?_⟩
  obtain ⟨suffix, eq, _⟩ := evaluating_split [i] done
  have good := ready.1
  rw [eq, actsFormed_append, Bool.and_eq_true] at good
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 (acts_wellFormed laws well good.1)) good.2
  rw [eq, State.applyAll_append, State.readsVal, kept.names.canon (named_of_readsVal read)]
  exact kept.nodes.isVal read

/-- Use the symbolic transfer itself for the source and formation facts.
In particular the starting state need not be the point's state. -/
theorem PathInputs.of_transfer {R : Reader} {src : SourceProgram} {p : SPt}
    {initial : State (R.setting src)} {pre later tail : List (Act (R.setting src))}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name)
    (transfer : (p, some initial, pre ++ later ++ tail) ∈ (R.symbolic src).transfers (R.derives src))
    (sources : PathSources f (pre ++ later ++ tail))
    {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) initial pre a b prior out) (held : out v)
    (covers : CoversUnder (R.setting src) (initial.applyAll pre) b v)
    (reuse : ∀ i, Supplied pre i → ∀ z, offsetAt (initial.applyAll pre) v i = some z →
      Reused initial pre a prior i z) :
    PathInputs f initial pre later v := by
  have along := walked_along (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p initial (pre ++ later ++ tail)
  obtain ⟨⟨wf, _⟩, walk⟩ := along [] _ transfer fn rfl
  obtain ⟨⟨after, good⟩, _⟩ := along pre (later ++ tail) transfer fn (List.append_assoc _ _ _)
  have ready := transfers_formed R src accepts reads _ initial _ transfer
  have prefixFormed := ready
  rw [List.append_assoc, actsFormed_append, Bool.and_eq_true] at prefixFormed
  refine PathInputs.of_sources laws (wellFormed_iff.2 wf) ready walk sources ?_
    (fun i supplied z value read => supplied_typed laws reads.counts supplied (wellFormed_iff.2 wf)
      prefixFormed.1 taken held covers read value (reuse i supplied z value))
  intro r d formal
  rw [formal_known after, good.known] at formal
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  exact known_param reads hf entry (RootTypes.entry_formed placed entry) (r, d) (mem_of_lookup _ formal)

end Kernel.LedAlike
