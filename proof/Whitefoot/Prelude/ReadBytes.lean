module

public import Whitefoot.SyntaxProof.LiteralRecord
public import Whitefoot.SyntaxProof.WorkedBytes
public import Whitefoot.Prelude.ReadData

/-!
# The function fence's bytes and their tokens

The kernel checks that the fence's bytes are the literal ones and that raw
formation of them gives the tokens of the literal items. The checks of the
fence are in separate modules so that no build holds the memory of all.
-/

@[expose] public section


namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem lines_eq : functionLines = fenceLines.map String.ofList := by decide +kernel

/-- The fence's bytes are the literal ones. -/
theorem fence_bytes : bytesOf ("\n".intercalate functionLines) = fenceBytes := by
  unfold bytesOf
  rw [lines_eq, String.toList_intercalate, List.map_map, newline_toList,
    show (String.toList ∘ String.ofList) = id from funext fun _ => String.toList_ofList, List.map_id]
  decide +kernel

/-- Raw formation of the fence forms the tokens of its items. -/
theorem fence_forms : formsTo 0 fenceBytes (CTree.ctoksList fenceItems) = true := by decide +kernel

end Kernel.Prelude
