import Fixtures.MemberCopies
import Fixtures.PendingPaths

/-! # Two readings of the step that enters `put` [REF-1, PAR-1]

The call of `put` stands in a member of the group beside the assignment. The
machine keeps what `work` was passed with `work`'s activation, and no member has
a binding of that name. Read at the member's activation, the call's argument
selects nothing at this step (`entry_unread`). Read where each name of the frame
belongs, it selects at the same step the element `put` was handed
(`entry_read`). -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

/-- Whether the frame that calls `put` finds no `a` at its own activation, and
finds at `work`'s the element `put` is handed. -/
def gapAt (g : Frame SourcePt) : Bool := real.site g.point == some ("work", 7) && entryGap (ms 12) g 0 slotAt

theorem gap_found : (head (ms 12) [2, 0]).any gapAt = true := by decide +kernel

/-- The step, with the node its frame stands at. -/
theorem entry_begins : ∃ st g, BeginsAt termCode env (ms 12) [2, 0] st g (ms 13) ([2, 0], 1) ∧
    g.act = ([2, 0], 0) ∧ AtNode prog real g.point "work" 7 workF workBody ∧ entryGap (ms 12) g 0 slotAt = true := by
  obtain ⟨st, g, begins, act⟩ := begun_at (j := 12) (a := ([2, 0], 0)) (act := ([2, 0], 1)) (by decide)
  have begins : BeginsAt termCode env (ms 12) [2, 0] st g (ms 13) ([2, 0], 1) := begins
  have found := gap_found
  rw [head_of begins.running] at found
  obtain ⟨site, gap⟩ := Bool.and_eq_true_iff.mp (show gapAt g = true from found)
  exact ⟨st, g, begins, act, ⟨eq_of_beq site, by kernel_rfl, rfl⟩, gap⟩

/-- Every name read at the member's own activation: the argument was passed
nothing. -/
theorem entry_unread {g : Frame SourcePt} (gap : entryGap (ms 12) g 0 slotAt = true) :
    ¬ PassedPathsStand real (ms 12) g "work" 7 putF.boundary putSite.args (ms 13) ([2, 0], 1) :=
  entryGap_not_standing (path := at_ "a") gap rfl (by kernel_rfl)

section
attribute [local instance] SourceNaming.naming

/-- Each name read where it belongs: the argument was passed at the same step,
from the same machine to the same machine. -/
theorem entry_read {st : Strand SourcePt} {g : Frame SourcePt}
    (begins : BeginsAt termCode env (ms 12) [2, 0] st g (ms 13) ([2, 0], 1))
    (node : AtNode prog real g.point "work" 7 workF workBody) :
    PassedPathsStand real (ms 12) g "work" 7 putF.boundary putSite.args (ms 13) ([2, 0], 1) :=
  passed_stand _ _ _ _ _ _ _ _ _ _ _ _ begins (FiniteRun.onward run_to (by decide) (Nat.le_refl _)) node rfl put_boundary

/-- The frame that calls `put`, read at index `i`, reaches the element `put` is
handed. -/
def reachesSlot (g : Frame SourcePt) (root : SRoot) (i : Nat) : Bool :=
  (concretize cellsOf (fun _ => i) (g.view (ms 12).store) g.act ⟨root, [.index arrayCell (.at 0)]⟩).any fun x =>
    ArgumentPathCases.Entry.isOne (some x) (slotAt.renamed g.rooted)

/-- The index of the other iteration, and the other parameter, reach another
element. -/
theorem entry_exact : ((head (ms 12) [2, 0]).any fun g => reachesSlot g (.refParam "a") 0 &&
    !reachesSlot g (.refParam "a") 1 && !reachesSlot g (.refParam "b") 0) = true := by decide +kernel

end

#print axioms entry_unread
#print axioms entry_read

end MemberProbe.CopyCases.Pending
