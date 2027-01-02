module

public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.SourceLaunches

/-!
# The members of a site that lists no cell start from one store

A member of a site that lists no cell has no copy to vary: each lawful start of its runs alone is the launch
itself, and the two runs `MemberSite.Contributions` compares are one. What
that statement asks beside the comparison, that no row names a copy and none
ends an atomic statement, the derivation's soundness gives for a member whose
obligations it proved (`ObligationsSound`), as it did for each member a taken
launch starts.

Of a site that lists a cell the two runs differ in the copies, and nothing here
says so: #2186 owes the targets and the contributions of such a site.
-/

@[expose] public section


namespace Kernel

/-- The targets of a taken site that lists no cell and what its members' runs
alone leave [PAR-4], from the soundness of the member's obligations. A site
that lists one owes both (#2186). -/
theorem siteCode_contributions {Q : Type} {c : Started SiteCode} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {m : Machine SourcePt} (sound : ObligationsSound c J V den env m) (sites : SitesFaithfulIn c J V den env m)
    (permitted : PermittedChoice J V env) (T : CellDomain) :
    ∀ b : MemberSite SourcePt, b.Occurs c env m → b.cells = [] → b.Targets c env V den T ∧ b.Contributions c env T := by
  intro b occurs bare
  refine ⟨?_, ?_⟩
  · exact MemberSite.targets_none bare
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
    refine ⟨fun x found => by simp [bare] at found, ?_, ?_⟩
    · unfold MemberSite.CopyStarts
      rw [bare]
      exact ⟨.inl rfl, fun x found => by simp at found⟩
    · intro s t first second u run
      have es := one s first
      have et := one t second
      subst es et
      have alone : StepsAlone c env.solo y (fun _ => True) b.start u := run
      obtain ⟨_, row, names, _⟩ := sound y k b.start birth proved u alone
      exact ⟨⟨names, row.endsNoStatement⟩, u, run, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl,
        fun _ _ _ _ => ⟨fun x found => by simp [bare] at found, fun i hi => by simp [bare] at hi⟩,
        fun _ _ _ x found => by simp [bare] at found⟩

/-- No launch read from a source lists a cell: the permission admits disjoint
accesses alone [PAR-1]. -/
theorem siteCode_noCells {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {b : MemberSite SourcePt}
    (occurs : b.Occurs c env m) : b.cells = [] := by
  obtain ⟨_, _, _, _, _, ⟨_, row⟩, _⟩ := occurs
  obtain ⟨s, _, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  rw [listed, SourceSite.launchCells, SourceSite.cells_nil]
  rfl

/-- No launch of a source has a cell whose value could be unlawful. -/
theorem siteCode_lawful {c : Started SiteCode} {env : Env} {m : Machine SourcePt} (T : CellDomain) :
    CellsLawfulIn c T env m := by
  intro m₀ st f fs s' es accs cells next x _ _ _ _ _ row part
  obtain ⟨s, _, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have none_ : cells = [] := by
    rw [listed, SourceSite.launchCells, SourceSite.cells_nil]
    rfl
  subst none_
  obtain ⟨_, at_, _⟩ := part
  simp at at_

/-- The targets and the contributions of each taken site of a source. -/
theorem siteCode_sites {Q : Type} {c : Started SiteCode} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {m : Machine SourcePt} (sound : ObligationsSound c J V den env m) (sites : SitesFaithfulIn c J V den env m)
    (permitted : PermittedChoice J V env) (T : CellDomain) :
    ∀ b : MemberSite SourcePt, b.Occurs c env m → b.Targets c env V den T ∧ b.Contributions c env T :=
  fun b occurs => siteCode_contributions sound sites permitted T b occurs (siteCode_noCells occurs)

end Kernel
