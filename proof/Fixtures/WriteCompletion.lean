import Whitefoot.CallProof.WriteJoint

/-! # The end of a member against its other transfers [PAR-2, GIVE-1] -/

namespace WriteCompletion
open Kernel Kernel.CallProof

private def member : MemberAt :=
  { fn := "main", region := [2], base := ([], 0), outer := [], given := [], seen := [], bound := [] }

private def frame (q : SourcePt) : Frame SourcePt := { point := q, act := ([0], 0), origin := [0] }

private def strand (fs : List (Frame SourcePt)) : Strand SourcePt := { id := [0], frames := fs }

-- The statement after the member's own is outside its region. A
-- statement of a block below it is not, and does not end the member.
example : member.next { fn := "main", pos := [3] } = memberEndPoint member := next_outside rfl
example : member.next { fn := "main", pos := [2, 0, 1] } ≠ memberEndPoint member := by decide

example : Completed member (strand [frame (memberEndPoint member)]) := ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩
example : Completed member (strand []) := ⟨rfl, .inl rfl⟩

example : ¬ Completed member (strand [frame (member.next { fn := "main", pos := [2] })]) := by
  rintro ⟨_, none_ | ⟨f, one, here⟩⟩
  · cases none_
  · cases one
    exact absurd here (by decide)

-- A callee above the member's own frame has not completed it.
example (q : SourcePt) : ¬ Completed member (strand [frame q, frame (memberEndPoint member)]) := by
  rintro ⟨_, none_ | ⟨f, one, here⟩⟩
  · cases none_
  · cases one

example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p i t : Nat}
    {w : MemberAt} {y : StrandId} (run : RunTo c env ms p) (has : c.code.hasMember w = true)
    (first : Completes ms w y i) (after : i < t) (le : t ≤ p) : ¬ Completes ms w y t :=
  first.once run has after le

end WriteCompletion
