import Whitefoot.ConcurrencyProof.StrandOrigins

/-! # The activations a step begins, ends and leaves

At a reached machine the activation of each frame of each strand exists
(`frameActivationsExist`), from the invariant of `StrandOrigins.lean`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

/-- The activation of every frame of every strand of a reached machine
exists. -/
theorem frameActivationsExist : FrameActivationsExist := by
  intro C P _ c env m s st reach hs f hf
  exact StrandOrigins.frameLive reach hs hf

end Kernel
