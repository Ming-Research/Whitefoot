module

public import Whitefoot.SyntaxProof.LiteralRecord
public import Whitefoot.Prelude.ReadData

/-!
# The function fence's items derive `item`

The kernel checks the literal items' trees in two halves.
-/

@[expose] public section


namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem front_derives :
    ∀ c ∈ fenceFront, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

private theorem back_derives :
    ∀ c ∈ fenceBack, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Each item of the fence is a derivation of `item`. -/
theorem fence_derives :
    ∀ c ∈ fenceItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact front_derives c h
  · exact back_derives c h

end Kernel.Prelude
