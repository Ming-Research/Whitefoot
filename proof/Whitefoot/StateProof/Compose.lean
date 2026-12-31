module

public import Whitefoot.StateProof.Edges
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Values
public import Whitefoot.StateProof.ValuesFor

/-!
# Composition of the L8 proofs (#893)

The value and edge proofs together establish `SourceFactsHold` for acts
other than writes. Writes have their own statement, `WriteKeepsCovered`.
-/

@[expose] public section


namespace Kernel

open StateProof

theorem sourceFactsHold : SourceFactsHold :=
  sourceFactsHold_of_pieces (ValueActs.valueActsCovered transfersExtend)
    (edgeActsCovered_of transfersExtend valuesForCovered)

#print axioms sourceFactsHold

end Kernel
