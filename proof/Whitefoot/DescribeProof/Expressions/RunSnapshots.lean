module

public import Whitefoot.DescribeProof.ReferentVersions.Origins

/-!
# Formal versions at a slice without a projection (#2272)

A slice itself supplies no through path. Recover the version at the
actual prefix, keeping the original capture's ordinals even when the
selected reference was copied before its parameter was reassigned.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof ReferentVersions FormalsApart

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {r ver : String} {d : FormalReads}

/-- The version and its occupied slots are about the same formal. -/
structure SliceVersion (st : State σ) (v : SValuation) (r : String) (d : FormalReads) : Prop where
  content : ReferentContent st v r
  filled : ∀ ver, st.rootVer r = some ver → ∀ h, contentIn (evalAll σ v st) d.capture = some h →
    FilledSlots h (contentValue (evalAll σ v st) ver)

theorem SliceVersion.tracked (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {row : List RowEntry} {alive : String → Prop}
    (values : AtFormals st v (ValueAt σ row alive a.store)) (formal : st.formal? r = some d)
    (follow : Tracked row alive r d) : SliceVersion st v r d := by
  obtain ⟨x, ty, c, root, type, capture, holds⟩ := values.current laws cover formal
  obtain ⟨w, value⟩ := Option.isSome_iff_exists.mp (holds.present follow)
  refine ⟨⟨x, ty, w, root, type, value, ?_⟩, ?_⟩
  · rw [Iterations.projection_mode formal, ← value]
    exact holds.base follow
  · intro y current h found
    rw [← Option.some.inj (root.symm.trans current), ← Option.some.inj (capture.symm.trans found)]
    exact holds.filled follow

theorem SliceVersion.of_entry (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    (same : contentValue (evalAll σ v st) ver = contentValue (evalAll σ v st) (entryVerName r)) :
    SliceVersion st v r d := by
  obtain ⟨ty, w, type, value, fits⟩ := ReferentVersions.snapshot laws cover formal root
  refine ⟨⟨ver, ty, w, root, type, same.trans value, fits⟩, ?_⟩
  intro y current h found
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
  rw [← Option.some.inj (root.symm.trans current), ← Option.some.inj (parts.capture.symm.trans found),
    same, parts.snapshot]
  exact filled_capture parts.held

end Kernel.DescribeProof
