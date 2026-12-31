module

public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Extend.ValuesFor

/-!
# The entry state is well formed: `EntryWellFormed`

The entry's roots are well formed where the signature is formed
(`entryRoots_wellFormed`, piece 5). The entry state then reads the names its
clauses need (`valuesFor_inv`) and adds facts, each only where the state can
read it (`addMapped_wf`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

variable {σ : StateSetting}

/-- A fold of steps that keep a state well formed keeps it well formed. -/
theorem wf_foldl {α : Type} {g : State σ → α → State σ} {l : List α} {st : State σ} (w : WF st)
    (hg : ∀ s, WF s → ∀ a ∈ l, WF (g s a)) : WF (l.foldl g st) :=
  foldl_inv WF l (fun s a ha h => hg s h a ha) st w

end Extend
end StateProof

open StateProof StateProof.Extend

theorem entryWellFormed : EntryWellFormed := by
  intro σ hl sig hf
  have w0 := wellFormed_iff.1 (entryRoots_wellFormed hl hf)
  apply WF.wellFormed
  unfold stateAtEntry
  dsimp only
  refine wf_foldl (wf_foldl (valuesFor_inv hl w0 _ _ _).wf ?_) ?_
  · intro s ws a _
    obtain ⟨c, i⟩ := a
    exact (addMapped_wf ws _ _ _ _ none (Or.inl rfl)).2
  · intro s ws a _
    obtain ⟨c, i⟩ := a
    exact (addMapped_wf ws _ _ _ _ none (Or.inl rfl)).2

end Kernel
