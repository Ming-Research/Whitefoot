import Whitefoot.DescribeProof.ReferentVersions.TrackedTargets
import Whitefoot.DescribeProof.ReferentVersions.ParameterRoots

/-! # Future targets that retain the captured entry value (#2263) -/

namespace Kernel.ReferentVersions

open StateProof DescribeProof

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {later : List (Act σ)}

/-- A join or a back edge may change the name of a version without
changing its contents. Compare the values under this prefix's valuation. -/
def ChangedSnapshot (st : State σ) (v : SValuation) (r : String) : Prop :=
  ∃ ver, st.rootVer r = some ver ∧
    contentValue (evalAll σ v st) ver ≠ contentValue (evalAll σ v st) (entryVerName r)

/-- The entry capture remains typed even when its original holder has
been assigned another reference. The snapshot records every range slot
at its original ordinal, including those outside a later subrange. -/
theorem snapshot_targets (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (roots : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true) :
    TargetVersionsAt (fun r => ¬ ChangedSnapshot st v r) st v later := by
  have equal : ∀ r ver, st.rootVer r = some ver → ¬ ChangedSnapshot st v r →
      contentValue (evalAll σ v st) ver = contentValue (evalAll σ v st) (entryVerName r) :=
    fun _ ver root same => Classical.byContradiction fun ne => same ⟨ver, root, ne⟩
  constructor
  · intro act mem ref path place t target selected same known
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (roots _ _ formal)
    obtain ⟨ty, w, typed, value, base⟩ := snapshot laws cover formal root
    exact ⟨ver, ty, w, root, typed, (equal _ _ root same).trans value, base⟩
  · intro act mem ref path place t target selected same i rest below more d formal mode
      b es ks cap j p slot ver w root value
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ root)
    dsimp only at agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
    rw [equal _ _ root same, parts.snapshot] at value
    exact filled_capture parts.held b es ks (Option.some.inj (parts.capture.symm.trans cap)) j p slot w value

/-- Partition by root, keeping the original selection and the same
future act and slot on both sides. -/
theorem targets_by_cases {P Q : String → Prop}
    (left : TargetVersionsAt P st v later) (right : TargetVersionsAt Q st v later)
    (all : ∀ r, P r ∨ Q r) : TargetVersionsAt (fun _ => True) st v later where
  contents := by
    intro act mem ref path place t target selected _ known
    rcases all t.root with one | two
    · exact left.contents act mem ref path place t target selected one known
    exact right.contents act mem ref path place t target selected two known
  elements := by
    intro act mem ref path place t target selected _
    rcases all t.root with one | two
    · exact left.elements act mem ref path place t target selected one
    exact right.elements act mem ref path place t target selected two

/-- The independent target proof only needs provenance for versions
that differ from their entry snapshot. No row cuts or validity of the
current holder are assumed in the unchanged case. -/
theorem targets_of_changes {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (changed : ∀ p S first inputs, VersionStart R src m prior p S first inputs →
      ∀ pre post : List (Act (R.setting src)),
      (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
      ∀ b out, ActsTaken (R.setting src) S pre first b inputs out →
      ∀ u, out u → CoversUnder (R.setting src) (S.applyAll pre) b u →
        TargetVersionsAt (ChangedSnapshot (S.applyAll pre) u) (S.applyAll pre) u post) :
    TargetVersionsThere R src env start m prior := by
  rintro p S first inputs origin _ pre post listed rfl b out taken u given cover
  exact targets_by_cases (changed p S first inputs origin pre post listed b out taken u given cover)
    (snapshot_targets laws cover fun _ _ formal => transfer_versions accepts reads laws listed formal)
    fun r => Classical.em (ChangedSnapshot (S.applyAll pre) u r)

end Kernel.ReferentVersions
