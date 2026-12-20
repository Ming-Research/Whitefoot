import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowEditShares
import Whitefoot.OwnProofs.RowPrefixes
import Whitefoot.OwnProofs.StackOrder

/-!
# Part L4, block D, part 4d: selections at a self-call

The arguments of a self-call may use references rebound earlier in
the node. Its comparison needs one map at the boundary before the
call. Use only the boundary clause of the sharing induction. Neither
the row's output agreement nor the agreement of the next frame is
available here.
-/

namespace Kernel

/-- At a cut of the stack, no older frame has this activation. -/
theorem framesDistinct : FramesDistinct := by
  intro C P Ty _ _ R m sid st f reached running g mem same
  obtain ⟨rest, head⟩ := running.2.2.2.2.2
  have order := (waitingStackOrder C P Ty R m reached).1 st
    (List.mem_of_find?_eq_some running.2.2.1) [] f rest head
  rw [head] at mem
  rcases List.mem_cons.mp mem with eq | older
  · exact eq
  have outside := List.all_eq_true.mp (Bool.and_eq_true_iff.mp order).2 g older
  simp [same] at outside

/-- Repack the individual witnesses for one boundary under the original
map, including the known and relative selections of the same location. -/
theorem RowContext.sharedAtBoundary {C P Ty : Type} [Code C P] [DecidableEq Ty]
    (d : RowContext C P Ty) (induct : RowSharingInduction) (pop : RowPopShares)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) :
    ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true := by
  obtain ⟨G, entry⟩ := d.shares
  have atCut := (induct framesDistinct rowComparisonSound rowPrefixCorrespondence
    RowBinding.rowBindingShares RowEditAccess.rowEditShares pop).1 C P Ty d G entry pre s prior cut
  refine ⟨G, List.all_eq_true.mpr ?_⟩
  intro h member
  cases hv : h.invalid with
  | some reason => simp [hv]
  | none =>
    obtain ⟨w, ⟨root, places, loc, holds, qual, typed⟩, below⟩ := atCut h member hv
    simp only [hv, Option.isSome_none, Bool.false_or, root, places, qual, Bool.true_and]
    exact List.any_eq_true.mpr ⟨w.loc, loc, by simp only [holds, typed, below, Bool.true_and]⟩

end Kernel
