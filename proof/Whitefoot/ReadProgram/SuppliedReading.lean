module

public import Whitefoot.ReadProgram.AcceptedSignatures
public import Whitefoot.ReadProgram.DeclarationTypes

/-! # What a library call's declaration says at the call and at the return -/

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- The caller's signature and the declaration at the return have one context,
their clauses in one order. -/
theorem supplied_contexts (ok : (reader g std).Accepts p) :
    ∀ caller offset t entry sig ty written d,
      ((reader g std).params p).target caller offset = some t → t.kind = .supplied entry →
      (reader g std).declaration p t.name = some (sig, ty, written) →
      ((reader g std).stateParams p).declared t.name = some d → sig.ctx = d.ctx :=
  fun _ _ _ _ _ _ _ _ found _ read decl => (declaration_types ok found read decl).2.2.2

/-- A function that closes shared state takes each argument by value. -/
theorem close_modes (ok : (reader g std).Accepts p) :
    ∀ caller offset t entry, ((reader g std).params p).target caller offset = some t →
      t.kind = .supplied entry → t.closes = true → ∀ q ∈ t.params, q.2 = .owned := by
  intro caller offset t entry found kind close q mem
  obtain ⟨a,s,_,_,which,params,applied⟩ := supplied_lookup ok found kind
  have all := (applied_params applied).2.2 (eq_of_beq (which.symm.trans close))
  rw [params] at mem
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
  exact all x inside

#print axioms supplied_contexts
#print axioms close_modes
end Kernel.ReadProgram
