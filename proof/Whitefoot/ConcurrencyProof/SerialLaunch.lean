import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# Launches between two adjacent levels

`SerialLaunch` says that the step that reaches an overlap site matches one a
level down. At a site the two levels treat alike both take it or neither does.
At a differing one the level below pushes the members' frames, and the first
member's run from what the cells hold begins (`LevelSite.varied`).
-/

namespace Kernel

/-- The step that reaches an overlap site matches the step that reaches it at
the level below, whether or not the two treat the site alike. -/
def SerialLaunch : Prop :=
  SerialStepsMatch .launch

end Kernel
