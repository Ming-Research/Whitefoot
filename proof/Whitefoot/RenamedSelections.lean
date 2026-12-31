module

public import Whitefoot.Places
public import Whitefoot.RootNames

/-!
# A selection with its roots renamed

`renamed` is used by the statements about members apart from the proofs of
`MemberSelections.lean`.
-/

@[expose] public section

namespace Kernel.MemberSelections

variable {g : Root → Root}

def renamed (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.start⟩ (es.map (Place.renamed g))

end Kernel.MemberSelections
