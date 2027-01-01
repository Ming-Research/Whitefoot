module

public import Whitefoot.ConcurrencyProof.MemberLineage.Paths
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls
public import Whitefoot.ConcurrencyLemmas

/-! # No overlapped member takes a waiting step

The machine's history gives the launch of each member that has not completed
(`Lineage.State`). The view that permitted that launch may not wait, and a
member whose next step waits has a view that may.
-/

@[expose] public section


namespace Kernel

theorem membersNeverWait : MembersNeverWait := by
  intro C P Q code c env J V den m permitted reach sites localRows s waits
  obtain ⟨openEnd, st, f, fs, store, evs, ctl, get, member, live, mode, pending, frames, row, wait⟩ := waits
  have id : st.id = s := Lineage.foundId get
  subst id
  have steps : Lineage.Preserves c env m := by
    apply Lineage.preservesOfRows localRows openEnd
    intro u v t turn mode pending run
    exact turn.row localRows sites permitted (Lineage.controls c env openEnd) mode pending run
  have here : PassesThrough c env m m := ⟨reach, .refl m⟩
  have state := steps.state here
  exact absurd member (by
    rw [state.contextOfWait get live here sites permitted mode pending frames row wait]
    decide)

end Kernel
