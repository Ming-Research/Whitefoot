module

public import Whitefoot.DescribeStatements.References
public import Whitefoot.StateProof.Selections

/-! # Reading a captured parameter at its referent type [REF-3] -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {d : FormalReads} {a : ArrivalAt σ} {c : Held} {ty : σ.Ty}

/-- What a captured place holds has the type of the parameter's referent. -/
theorem there_typed {p : Place} (held : captureTyped σ ty d.mode a.entry p c = true)
    (there : ReferentThere σ a.store ty c) : ReadBase σ ty (captureContents a.store c) d.mode.isSome := by
  cases c with
  | owned => cases held
  | ref =>
    simp only [captureTyped, Bool.and_eq_true] at held
    obtain ⟨_, eq, typed⟩ := there
    cases mode : d.mode with
    | some => rw [mode] at held; cases held.1.1
    | none =>
      intro y value
      cases eq.symm.trans value
      exact (Bool.and_eq_true_iff.mp typed).2
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at held
    rw [held.1.1.1.1]
    obtain ⟨_, _, _, _, el, elem, each⟩ := there
    refine ⟨el, projectRange a.store es, elem, rfl, ?_⟩
    intro i y value
    rw [projectRange_get] at value
    obtain ⟨q, slot, actual⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨_, same, typed⟩ := each q (List.mem_of_getElem? slot)
    cases same.symm.trans actual
    exact (Bool.and_eq_true_iff.mp typed).2

end Kernel.ReferentVersions
