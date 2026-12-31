module

public import Whitefoot.ConcurrencyProof.SerialReturn

/-!
# Calls and returns between two adjacent levels

`SerialCalls` says that a call, a return and a tail transfer each match one a
level down. A member's last return is where the starter's stack goes on to the
next member: in order the return ends the member's first activation, which the
taken member leaves to the join, and by `Family.Leaves` the reduction of its
copy gives what `LevelSite.varied` left in the cell (`member_returned`). Every
other step of the kind leaves the member running (`member_called`).
-/

@[expose] public section


namespace Kernel

/-- A call, a return or a tail transfer matches one step of the level below, a
member's last return included, after which the next member takes the steps. -/
def SerialCalls : Prop :=
  SerialStepsMatch .calls

open SerialMemberClose SerialMemberCalls SerialReturn in
theorem serialCalls : SerialCalls := by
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
      obtain ⟨os, o, x, later, y, run, rfl, _, _, held⟩ :=
        SerialMemberEffect.runs_member faithful pair level early raw ps
      obtain ⟨_, _, h⟩ := SerialMember.runner faithful run
      obtain ⟨empty, f, fs, store, evs, ctl, frames, row, calls⟩ := kind_calls h.look kind
      by_cases last : fs = [] ∧ ∃ r, ctl = .ret r
      · obtain ⟨rfl, r, rfl⟩ := last
        exact member_returned faithful run early step raw held sub empty frames row
      · exact member_called faithful run early step raw held sub empty frames row calls
          fun none r ret => last ⟨none, r, ret⟩

end Kernel
