module

public import Whitefoot.DescribeProof.RootTypes.ValueTypes
public import Whitefoot.StateJudgments

/-!
# An offset an act gave

The condition that a walked atom gave an offset its node.
-/

@[expose] public section

namespace Kernel.LedAlike

open DescribeProof FormsProof

variable {σ : StateSetting}

/-- The atom gave the offset a node, possibly by reusing one. -/
def OffsetMade (st : State σ) (walked : List (Act σ)) (i : String) : Prop :=
  ∃ init giver rest, walked = init ++ giver :: rest ∧ giver.gives i = true ∧
    ∃ t, RootTypes.valueTy (st.applyAll (init ++ [giver])) i = some t

end Kernel.LedAlike
