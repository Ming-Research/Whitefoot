module

import all Init.Data.String.Defs
public import Whitefoot.SecondCase
public import Whitefoot.SyntaxProof.RenderInverseLayout

/-!
# The second program's rendering

The second program's bytes are the canonical rendering of its tree [FORM-2].
The kernel compares the rendering with the program's lines as strings, and
takes the bytes of one line at a time: decoding the whole text as one string
takes gigabytes of memory
(`research/investigations/test-economy/proof-memory.md`).
-/

@[expose] public section


namespace Kernel

/-- The bytes of lines joined with their LFs are the bytes taken line by line. -/
theorem bytesOf_joinLines (lines : List String) :
    bytesOf (String.join (lines.map (· ++ "\n"))) = linesBytes lines := by
  induction lines with
  | nil =>
    rw [List.map_nil, String.join_nil, RenderInv.bytesOf_empty]
    rfl
  | cons l ls ih =>
    rw [List.map_cons, String.join_cons, RenderInv.bytesOf_append, RenderInv.bytesOf_append,
      RenderInv.bytesOf_lf, ih]
    simp only [linesBytes, List.flatMap_cons]

/-- The canonical rendering of the second program's tree is its text. -/
theorem secondCaseRendering :
    rendering secondCaseTree = String.join (secondCaseLines.map (· ++ "\n")) := by
  decide +kernel

theorem secondCaseBytes_lines : linesBytes secondCaseLines = secondCaseBytes := by
  decide +kernel

/-- The second program is canonical. -/
theorem secondCaseCanonical : canonical secondCaseTree secondCaseBytes = true := by
  unfold canonical
  rw [secondCaseRendering, bytesOf_joinLines, secondCaseBytes_lines]
  exact beq_self_eq_true _

end Kernel
