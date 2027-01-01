module

public import Whitefoot.ReadProgram.AcceptedSignatures
public import Whitefoot.ReadProgram.DeclarationTypes
public import Whitefoot.DescribeStatements.SuppliedTables

/-! # What a library call's declaration says at the call and at the return -/

@[expose] public section


namespace Kernel.ReadProgram
open DescribeProof.Returns (SuppliedContexts CloseModes)
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- The caller's signature and the declaration at the return have one context,
their clauses in one order. -/
theorem supplied_contexts (ok : (reader g std).Accepts p) : SuppliedContexts (reader g std) p :=
  fun _ _ _ _ _ _ _ _ found _ read decl => (declaration_types ok found read decl).2.2.2

/-- A function that closes shared state takes each argument by value. -/
theorem close_modes (ok : (reader g std).Accepts p) : CloseModes (reader g std) p := by
  intro caller offset t entry found kind close q mem
  obtain ⟨a,s,_,_,which,params,_,applied⟩ := supplied_lookup ok found kind
  have all := (applied_params applied).2.2 (eq_of_beq (which.symm.trans close))
  rw [params] at mem
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
  exact all x inside

#print axioms supplied_contexts
#print axioms close_modes
end Kernel.ReadProgram
