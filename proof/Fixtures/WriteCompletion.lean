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

example (c : Started SiteCode) : Completed c member (strand [frame (memberEndPoint member)]) :=
  .inl ⟨rfl, .inr ⟨_, rfl, .inl rfl⟩⟩
example (c : Started SiteCode) : Completed c member (strand []) := .inl ⟨rfl, .inl rfl⟩

-- A point of the region counts only where its row does nothing but leave.
-- The run of a call that ends a block is in WriteOrigins.lean.
example {c : Started SiteCode} (busy : ¬ ExitPoint c member (member.next { fn := "main", pos := [2] }) ([0], 0)) :
    ¬ Completed c member (strand [frame (member.next { fn := "main", pos := [2] })]) := by
  rintro (⟨_, none_ | ⟨f, one, here | exit⟩⟩ | ⟨⟨_, _, joining⟩, _⟩)
  · cases none_
  · cases one
    exact absurd here (by decide)
  · cases one
    exact busy exit
  · cases joining

-- A callee above the member's own frame has not completed it.
example (c : Started SiteCode) (q : SourcePt) :
    ¬ Completed c member (strand [frame q, frame (memberEndPoint member)]) := by
  rintro (⟨_, none_ | ⟨f, one, _⟩⟩ | ⟨⟨_, _, joining⟩, _⟩)
  · cases none_
  · cases one
  · cases joining

example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p i t : Nat}
    {w : MemberAt} {y : StrandId} (run : RunTo c env ms p) (has : c.code.hasMember w = true)
    (first : Completes c ms w y i) (after : i < t) (le : t ≤ p) : ¬ Completes c ms w y t :=
  first.once run has after le

end WriteCompletion
