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

/-- Prefix locality uses the actual rows and launch judgments, independently
of the comparison with an isolated run. -/
theorem Lineage.ofPrefix {C P Q : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (rows : RowsStayLocalIn c env m) (sites : SitesFaithfulIn c J V den env m)
    (choice : PermittedChoice J V env) (live : m.ended = none) : Lineage.Preserves c env m := by
  apply Lineage.preservesOfRows rows live
  intro u v t turn mode pending run
  exact turn.row rows sites choice (Lineage.controls c env live) mode pending run

theorem memberLineage : MemberLineage := by
  intro C P Q code c env J V den T m facts y k st start _ _ openEnd current live birth
  have steps := Lineage.ofPrefix facts.faithful.stayLocal facts.faithful.sites facts.permitted openEnd
  exact steps.history openEnd current live birth

end Kernel
