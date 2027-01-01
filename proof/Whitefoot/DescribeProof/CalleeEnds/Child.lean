module

public import Whitefoot.DescribeProof.WaysKept.Callers

/-!
# The birth of a started strand (#2189)

A strand record persists, so its birth precedes the observed return.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n first launch : Machine P}
  {prior later earlier : List (Machine P)} {s t : StrandId} {under : Strand P}

private theorem persists (reach : Reaches c env (Machine.start c) n) (path : Reaches c env n launch)
    (present : (n.strand? t).isSome = true) : (launch.strand? t).isSome = true := by
  induction path with
  | refl => exact present
  | step x y z src step _ ih =>
    apply ih (reach.tail step)
    obtain ⟨u, found⟩ := Option.isSome_iff_exists.1 present
    rcases FrameReach.record reach step found with same | ⟨_, _, _, _, same, _⟩ <;> rw [same] <;> rfl

theorem birth_before (ex : Execution c env (m :: prior))
    (born : (first :: launch :: earlier) <:+ prior) (absent : launch.strand? t = none)
    (before : (n :: later) <:+ prior) (running : n.strand? t = some under) :
    (first :: launch :: earlier) <:+ (n :: later) := by
  by_cases le : (n :: later).length ≤ (launch :: earlier).length
  · have prev := (List.suffix_cons _ _).trans born
    have sub := List.suffix_of_suffix_length_le before prev le
    have atLaunch := execution_suffix _ launch earlier ex (prev.trans (List.suffix_cons _ _))
    have atEnd := execution_suffix _ n later ex (before.trans (List.suffix_cons _ _))
    have present := persists (t := t) (newest_reached atEnd) (WaysKept.suffix_reaches _ _ atLaunch sub)
      (by rw [running]; rfl)
    rw [absent] at present
    cases present
  exact List.suffix_of_suffix_length_le born before (by simp only [List.length_cons] at le ⊢; omega)

end Kernel.DescribeProof.CalleeEnds
