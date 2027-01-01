module

public import Whitefoot.State

/-!
# The type of a name's value in a state

`valueTy` stands apart from the proofs of `RootTypes`, so that a statement which
names it does not wait for them.
-/

@[expose] public section

namespace Kernel.DescribeProof.RootTypes

variable {σ : StateSetting}

/-- The type of the value a name stands for in a state. -/
def valueTy (st : State σ) (x : String) : Option σ.Ty := st.tyOf (st.canon x)

end Kernel.DescribeProof.RootTypes
