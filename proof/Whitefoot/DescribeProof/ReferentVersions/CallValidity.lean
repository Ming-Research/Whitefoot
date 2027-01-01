module

public import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
public import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # A call cannot revive a fixed parameter (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

/-- At a covered argument valuation the parameter still holds its entry
reference. Compare validity at that same binding on both sides of the call. -/
theorem endedStayEnded : EndedStayEnded := by
  intro covered formed _ _ _ _ R w permits src env start received h free m prior so s id g hg body row
    ms p a inputs within trace name q a1 args a2 ended pre post info st into state taken possible place
    r d uses found live
  obtain ⟨n, later, rfl⟩ := traced_some trace
  obtain ⟨v, hv, cover⟩ := possible
  have valid := HeldReferences.returning_validity h covered formed free (so_at so within).execution
    s id p q a a1 args a2 ended pre info post st into state inputs trace taken v hv cover
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact (call_transfer h.accepts h.reads into state).1
  obtain ⟨wf, known⟩ := known_along h hg listed name
  have formal : (st.applyAll pre).formal? r = some d := by
    rw [KnownReferents.formal_known wf, known]
    exact found
  have fixed := SourceUse.fixed (p := p) (by unfold SourceUse; rw [name]; exact uses)
    (runsKnown covered formed h.static) h.accepts listed formal
  obtain ⟨_, kept, plain⟩ := fixed.roots pre [] (List.append_nil _).symm
  obtain ⟨_, root⟩ := Option.isSome_iff_exists.1 (transfer_versions h.accepts h.reads h.laws listed formal)
  obtain ⟨z, held, binding, _⟩ := binding_at h.laws cover formal root kept plain
  obtain ⟨ver, mem⟩ := binding.root
  have ref : held.targets.isSome = true := by
    have nonempty := binding.reference
    cases eq : held.targets <;> simp [eq] at nonempty ⊢
  unfold Unended at live ⊢
  rw [place, binding.place] at live
  rw [binding.place]
  exact valid _ ver z held mem fixed.own binding.place binding.holds ref live

end Kernel.ReferentVersions
