module

public import Whitefoot.Interpreter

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

@[expose] public section


namespace Kernel

/-- For the points of a code: the activation whose arrival a frame at a point
is, given the frame's own, and the point of the statement a member's point
belongs to. `saved` is the list of references a point holds for the members of
the launch there, where it is one that does. `plain` marks points read in the frame's own activation whichever
that is, by a test a walk can run. A code whose sites have no members has the
defaults. -/
class PointReading (P : Type) where
  act : P → ActId → ActId := fun _ own => own
  statement : P → P := id
  saved : P → Option (List (String × Held)) := fun _ => none
  plain : P → Bool := fun _ => true
  plain_act : ∀ p a, plain p = true → act p a = a := by intros; rfl

/-- Each point read in its frame's own activation, as code whose sites have no
members reads it. A statement that speaks of the machine's activations one by
one, a member's among them, is of this reading. -/
@[reducible] def PointReading.own (P : Type) : PointReading P := {}

/-- The activation a frame's arrival is read in: the one its statement
belongs to. -/
def Frame.readAct {P : Type} [PointReading P] (f : Frame P) : ActId := PointReading.act f.point f.act

end Kernel
