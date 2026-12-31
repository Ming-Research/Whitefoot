module

public import Whitefoot.ConcurrencyProof.SerialRowMember

/-!
# Rows between two adjacent levels

`SerialRows`: a row matches a row one level down. A row of the member that
takes the steps reads its own temporaries, which the run `LevelSite.varied`
gives in order, and a cell where the member reads its copy; what else it reads
the two machines share. That step is its starter's below
(`SerialRowMember.member_row`). A row of any other strand is the same row below
(`SerialMemberClose.outside_lowers`): the starter of an open site runs no row,
since it waits at its join.
-/

@[expose] public section


namespace Kernel

/-- A row that goes on, steps on an object, makes a host call or takes an input,
and each step of an atomic statement, matches one step of the level below. -/
def SerialRows : Prop :=
  SerialStepsMatch .rows

end Kernel

namespace Kernel

open SerialSites SerialMemberClose SerialRowMember in
theorem serialRows : SerialRows := by
  intro C P Q _ c env J T L m n faithful pair
  refine ⟨fun s n' early kind step => ?_, fun z n' e member early _ raw =>
    memberEffect C P Q c env J T L m n n' z e faithful pair member early raw⟩
  cases s with
  | host _ => cases kind
  | terminate => cases kind
  | strand z =>
    cases level : n.levelMember L z with
    | false =>
      refine outside_lowers faithful pair early level (fun launch => by rw [kind] at launch; cases launch)
        (fun o ho eq => ?_) step
      obtain ⟨st, look, idle, mode, _⟩ := ho.isOpen.waiting
      rw [eq] at look
      simp [serialKind, look, idle, mode] at kind
    | true =>
      obtain ⟨n₁, e, raw⟩ := stepBy_next (show stepBy c (env.below (L + 1)) n z = some n' from step)
      obtain rfl := ReplaySteps.commitOf step raw
      refine LevelRelated.of_each_over n₁.touches fun ps sub => ?_
      obtain ⟨os, o, x, later, y, run, rfl, frames, _, held⟩ :=
        SerialMemberEffect.runs_member faithful pair level early raw ps
      obtain ⟨_, _, h⟩ := SerialMember.runner faithful run
      cases owes : x.pending with
      | nil => exact member_row faithful run frames early owes kind step raw held sub
      | cons q rest => simp [serialKind, h.look, owes] at kind

end Kernel
