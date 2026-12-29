import Whitefoot.Interpreter

/-!
# Where an arrival at a point is read

STATE-1 speaks of an arrival of an activation at a statement. A member of an
overlap site is a statement of the activation that reached the site, though the
machine gives it an activation of its own [PAR-1]. `PointReading` says, for the
points of a code, whose arrival a frame at a point is and which statement the
point belongs to. What an arrival reads (`Arrivals.lean`) goes through it, so
that a member is read as the statement it is, and nowhere else is a member
told apart.
-/

namespace Kernel

/-- For the points of a code: the activation whose arrival a frame at a point
is, given the frame's own, and the point of the statement a member's point
belongs to. A code whose sites have no members has the defaults. -/
class PointReading (P : Type) where
  act : P → ActId → ActId := fun _ own => own
  statement : P → P := id

/-- The activation a frame's arrival is read in: the one its statement
belongs to. -/
def Frame.readAct {P : Type} [PointReading P] (f : Frame P) : ActId := PointReading.act f.point f.act

end Kernel
