import Whitefoot.SourceRowsProof
import Whitefoot.ConcurrencyProof.JoinSiblingsApart

/-!
# The members of a source's sites start from one store

A site of a source's code lists no cell (`SiteCode.rowAt_finishes`), so a
member has no copy to vary: each lawful start of its runs alone is the launch
itself, and the two runs `MemberSite.Contributions` compares are one. What
that statement asks beside the comparison, that no row names a copy and none
ends an atomic statement, the derivation's soundness gives for a member whose
obligations it proved (`ObligationsSound`), as it did for each member a taken
launch starts.

A site that accumulates a cell is outside `SiteCode`: whoever adds one to its
rows owes the comparison for it.
-/

namespace Kernel

/-- For every source, the targets of a taken site and what its members' runs
alone leave [PAR-4], from the soundness of the member's obligations. -/
theorem siteCode_contributions {Q : Type} {c : Started SiteCode} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {m : Machine SourcePt} (sound : ObligationsSound c J V den env m) (sites : SitesFaithfulIn c J V den env m)
    (permitted : PermittedChoice J V env) (T : Place → Owned → Prop) :
    ∀ b : MemberSite SourcePt, b.Occurs c env m → b.Targets V den T ∧ b.Contributions c env T := by
  intro b occurs
  have bare : b.cells = [] := by
    obtain ⟨_, _, _, _, _, ⟨_, row⟩, _⟩ := occurs
    exact own_execRow_finishes b.starter.reach (c.code.rowAt_finishes b.frame.point b.frame.act) row
  refine ⟨?_, ?_⟩
  · unfold MemberSite.Targets
    rw [bare]
    exact ⟨List.Pairwise.nil, fun cl mem => by cases mem⟩
  · unfold MemberSite.Contributions
    intro y k mem fresh
    have starts : b.Starts y k := JoinProtection.startsOf occurs mem fresh
    have birth : MemberStart c env m y k b.start :=
      ⟨b.before, b.starter.id, occurs.1, occurs.2.2.2.2.2.2.2.1, occurs.2.2.2.2.2.2.2.2, fresh, mem, starts.2.2.1⟩
    have proved := JoinSiblingsApart.provedAt sites permitted occurs starts
    have one : ∀ s, b.CopyStarts T y s → s = b.start.store := by
      intro s copies
      unfold MemberSite.CopyStarts at copies
      rw [bare] at copies
      rcases copies.1 with same | ⟨_, same⟩
      · exact same
      · exact same.trans rfl
    refine ⟨fun i cl found => by simp [bare] at found, ?_, ?_⟩
    · unfold MemberSite.CopyStarts
      rw [bare]
      exact ⟨.inl rfl, fun i cl found => by simp at found⟩
    · intro s t first second u run
      have es := one s first
      have et := one t second
      subst es et
      have alone : StepsAlone c env.solo y (fun _ => True) b.start u := run
      obtain ⟨_, row, names, _⟩ := sound y k b.start birth proved u alone
      exact ⟨⟨names, row.endsNoStatement⟩, u, run, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl,
        fun _ _ _ _ i cl found => by simp [bare] at found,
        fun _ _ _ i cl found => by simp [bare] at found⟩

end Kernel
