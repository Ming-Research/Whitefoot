module

public import Whitefoot.ReadProgram.HostParameters
public import Whitefoot.ReadProgram.DeclarationTypes

@[expose] public section

namespace Kernel.ReadProgram

attribute [local irreducible] project

/-- The installed tables identify the host declaration at every matching
body index. This check is independent of the execution of the call. -/
theorem acceptedHostDeclared {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) (w : Witness (reader g std)) :
    HostDeclared (staticMaps p w) p := by
  intro caller off t found fn writes kind sig ty written read d declared
  constructor
  · obtain ⟨_, hit, _, clauses⟩ := declaration_clauses read
    rw [declared] at hit
    cases hit
    exact clauses
  intro i body name get k x u v param ref
  change (project g p).mapping.name i = t.name at name
  change (project g p).calls.points.bodies.prog[i]? = some body at get
  obtain ⟨a, slot, own⟩ := host_parameters ok found kind read get name param ref
  refine ⟨a, slot, own, ?_⟩
  rw [host_runs ok w found kind read name (List.mem_of_getElem? param) ref]
  cases sig.ranges.lookup x <;> rfl

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.acceptedHostDeclared
