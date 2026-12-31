module

public import Whitefoot.ConcurrencyProof.MemberLineage.History
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls

/-! # Taken launches, joining ancestors and the lifetime of frame bindings (#1119)

Recover the actual launch and its suspended ancestors at the birth
step. Transport this history along each interval in the statement.
-/

@[expose] public section


namespace Kernel

theorem memberLineage : MemberLineage := by
  intro C P Q code c env J V den T m facts y k st start _ _ openEnd current live birth
  have steps : Lineage.Preserves c env m := by
    apply Lineage.preservesOfRows facts.faithful.stayLocal openEnd
    intro u v t turn mode pending run
    exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
      (Lineage.controls c env openEnd) mode pending run
  exact steps.history openEnd current live birth

end Kernel
