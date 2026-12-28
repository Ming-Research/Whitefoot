import Whitefoot.DescribeProof.WaysKept.Heads
import Whitefoot.DescribeStatements

/-!
# Following a reference after a call (#2136)

A target can lead to a place above the one selected, or to a range's
base, even when the range is empty. At all the strict ancestors of
such a place the history keeps the head. At a base it keeps the head
too.
-/

namespace Kernel.WaysKept

variable {s t : Store} {h : Held}

/-- The strict ancestors of the targets and the whole paths to the
range base and selecting sets keep their heads. -/
def HeadsKept (s t : Store) (h : Held) : Prop :=
  ∀ z d : Place, d.covers z = true → (z ∈ heldPlaces h ∧ d ≠ z) ∨ z ∈ h.support.places →
    RowKept.SameHead (s.get? d) (t.get? d)

/-- In particular, every tag the type steps read on the way is unchanged. -/
theorem HeadsKept.tags (heads : HeadsKept s t h) (z : Place) (mem : z ∈ heldPlaces h)
    (d : Place) (above : d.covers z = true) (ne : d ≠ z) : tagAt t d = tagAt s d :=
  StepHeads.head_tag (heads z d above (.inl ⟨mem, ne⟩))

/-- Support includes the base even for an empty range. Its own tag
and the tags above it are preserved. -/
theorem HeadsKept.support_tags (heads : HeadsKept s t h) (z : Place) (mem : z ∈ h.support.places)
    (d : Place) (above : d.covers z = true) : tagAt t d = tagAt s d :=
  StepHeads.head_tag (heads z d above (.inr mem))

end Kernel.WaysKept
