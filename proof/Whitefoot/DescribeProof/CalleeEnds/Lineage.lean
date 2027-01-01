module

public import Whitefoot.DescribeProof.CallPath

/-! # The stack of a started strand

A child can return only if its stack stayed nonempty since birth, so its first
activation and those that transfers put in its place take up the whole interval.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FrameReach

variable {C P : Type} [Code C P] {c : C} {env : Env}
  {first launch m n : Machine P} {s : StrandId}
  {earlier later : List (Machine P)}

private theorem deep_before (ex : Execution c env (n :: later))
    (last : Deep n s 0) (sub : (m :: earlier) <:+ (n :: later)) : Deep m s 0 := by
  induction later generalizing n with
  | nil =>
    rcases List.suffix_cons_iff.mp sub with eq | short
    · cases eq
      exact last
    exact absurd (List.suffix_nil.mp short) (List.cons_ne_nil _ _)
  | cons u prior ih =>
    rcases List.suffix_cons_iff.mp sub with eq | short
    · cases eq
      exact last
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    refine ih older ?_ short
    intro x look
    rcases FrameReach.record (newest_reached older) step look with same | ⟨y, _, _, _, found, moved⟩
    · exact last x same
    have live : FrameReach.keys y ≠ [] := by
      have len := last y found
      intro eq
      rw [List.map_eq_nil_iff.mp eq] at len
      exact Nat.lt_irrefl _ len
    apply Nat.pos_of_ne_zero
    intro zero
    have empty : FrameReach.keys x = [] := by simp [FrameReach.keys, List.eq_nil_of_length_eq_zero zero]
    cases moved.turn with
    | same hk | drop hk | joined _ hk => exact live (hk.trans empty)
    | push _ _ hk | pop _ _ hk | discard _ _ hk | tail _ _ hk | link _ _ hk =>
      cases empty.symm.trans hk

theorem child_interval (ex : Execution c env (n :: later))
    (born : (first :: launch :: earlier) <:+ (n :: later))
    {under : Strand P} {h : Frame P} (found : n.strand? s = some under)
    (alone : under.frames = [h]) : AboveIn s 0 first launch earlier (n :: later) := by
  refine ⟨born, fun u l sub _ => deep_before ex ?_ sub⟩
  intro y look
  cases found.symm.trans look
  simp [alone]

end Kernel.DescribeProof.CalleeEnds
