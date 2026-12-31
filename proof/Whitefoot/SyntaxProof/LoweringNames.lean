module

public import Whitefoot.Analysis

/-!
# The name conditions for lowering

The production names distinguish the roots of the EBNF trees. The separator
of a decision name occurs in neither a production name nor a reference.
These are checks on the source grammar, before any rule is numbered.
-/

@[expose] public section


namespace Kernel.LoweringProof

mutual
def cleanRefs : Ebnf → Bool
  | .term _ => true
  | .ref name => isProductionName name
  | .seq xs | .alt xs => cleanList xs
  | .opt x | .star x | .plus x => cleanRefs x

def cleanList : List Ebnf → Bool
  | [] => true
  | x :: xs => cleanRefs x && cleanList xs
end

theorem distinctNames : (grammar.map Production.name).Nodup := by
  decide +kernel

theorem cleanNames :
    grammar.all (fun p => isProductionName p.name && cleanRefs p.rhs) = true := by
  decide +kernel

end Kernel.LoweringProof
