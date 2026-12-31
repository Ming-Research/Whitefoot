module

public import Whitefoot.DescribeProof.MemberRunReading
public import Whitefoot.DescribeProof.Forms.StartScope

/-!
# The first statement's scope across a run

The first statement need not be the one that installs a member exchange.
A call may precede that member. Use the order of the site's statements to
find each earlier binding in the actual member's scope.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

variable {fn : SourceFn} {site : SourceSite} {p : SPos} {pi : PosInfo} {n : String}

theorem firstInMember {t : Tree} (atFirst : stmtAt fn.body site.first = some t)
    (pos : p ∈ site.positions) (info : posInfo fn p = some pi)
    (first : n ∈ scopeOfPoint fn site.first 0) : n ∈ pi.here := by
  unfold posInfo at info
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
  change n ∈ scopeOfPoint fn p 0
  obtain ⟨eq, even⟩ := OwedJoins.snoc_of_statement atFirst
  unfold SourceSite.positions at pos
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp pos
  rw [eq] at atFirst first
  cases k with
  | zero => exact first
  | succ k =>
    unfold scopeOfPoint
    exact List.mem_append_right _ (FormsProof.roots_later (j := site.first.getLast?.getD 0 + k.succ) atFirst even (by omega) n first)

theorem firstOutside {c : SiteCode} (formed : SitesFormed c) (hs : site ∈ c.sites)
    (form : site.form = .run) (body : c.base.source.fn? site.fn = some fn)
    (pos : p ∈ site.positions) (info : posInfo fn p = some pi)
    (first : n ∈ scopeOfPoint fn site.first 0) : n ∈ namesOutside fn p pi.here := by
  obtain ⟨f, found, _, shape⟩ := formed site hs
  cases found.symm.trans body
  simp only [form] at shape
  obtain ⟨_, head⟩ := SiteEdges.positions_cons shape.1 shape.2.1
  obtain ⟨_, made⟩ := shape.2.2.1 none ([], 0) [] site.first (by rw [head]; exact List.mem_cons_self)
  unfold siteMember at made
  split at made
  · cases made
  rename_i firstInfo known
  unfold posInfo at known
  obtain ⟨_, atFirst, _⟩ := Option.map_eq_some_iff.mp known
  exact List.mem_append_left _ (List.mem_append_left _ (firstInMember atFirst pos info first))

#print axioms firstOutside

end Kernel.DescribeProof.MemberStacks
