module

public import Whitefoot.SyntaxProof.WorkedRender

/-!
# The worked example is its own canonical rendering

From the kernel's rendering of the literal tree (`WorkedRender.lean`). Both
sides are unfolded to the bytes of the same string, so that the kernel never
compares the rendering's bytes with the example's by evaluating them.
-/

@[expose] public section


namespace Kernel

/-- The example is its own canonical rendering. -/
theorem canonical_ex : canonical exTree workedExample = true := by
  unfold canonical workedExample
  rw [rendering_ex]
  exact beq_self_eq_true _

end Kernel
