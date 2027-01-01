module

public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.StateProof.Header.Iterations

/-! # Type of a projected root's entry capture [REF-1] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing HeldReferences

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- The entry capture of a projected root refers to a value of the type its
versions have. -/
theorem capture_type (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v) {root c ev : String}
    (proj : S.projectionOf root = some c) (ver : S.rootVer root = some ev) :
    S.canon c = c ∧ (S.tyOf c).bind σ.referent = S.tyOf ev := by
  obtain ⟨d, formal, _, rfl⟩ := projection_formal proj
  have mem := known_of_formal formal
  refine ⟨canon_of_has wf (has_of_isVal (wf_known wf (root, d) mem).2), ?_⟩
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨_, t, parts⟩ := Iterations.formalParts_of laws agree
  unfold State.WellFormed at wf
  simp only [Bool.and_eq_true] at wf
  have here := List.all_eq_true.1 wf.2.2.2.2 (root, d) mem
  simp only [Bool.and_eq_true] at here
  obtain ⟨ty, typed, same⟩ := (Option.any_eq_true _ _).1 here.2
  exact typed.trans ((sameTy_some laws same).symm.trans (parts.entryTy.trans parts.verTy.symm))

end Kernel.DescribeProof.SavedPlaces
