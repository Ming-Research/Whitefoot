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

/-- A binding in the starting scope that is never classified as a reference
cannot be rebound by the member's reference hand-back. -/
theorem InScope.owned {c : SiteCode} {m : Machine SourcePt} {g : Frame SourcePt}
    (formed : SitesFormed c) (hs : site ∈ c.sites) (form : site.form = .run)
    (body : c.base.source.fn? site.fn = some fn) (pos : p ∈ site.positions)
    (info : posInfo fn p = some pi) (first : n ∈ scopeOfPoint fn site.first 0)
    (kind : isReference fn ((fnPositions fn).length + 1) n = false)
    (value : ∀ v, m.store.root? (.binding (homeIn g.point.inside g.act n) n) = some v → v.targets = none) :
    InScope m g fn p pi (reaching g.point.inside g.act) n := by
  refine .inl ⟨rfl, .inr (.inl ⟨firstOutside formed hs form body pos info first, ?_⟩), ?_⟩
  · intro bound
    unfold boundRefs at bound
    have yes := (List.mem_filter.mp bound).2
    simp [kind] at yes
  · intro v get d name target
    have plain := value v get
    cases v with
    | owned => cases target
    | ref | range => cases plain

/-- Even a local whose scope ended is seen if its declaration lies outside
the member. The only remaining binding roots are internal declarations
and the machine's hidden counted-loop captures. -/
theorem bindingOrigin (info : posInfo fn p = some pi) (root : n ∈ bindingRoots fn) :
    n ∈ namesOutside fn p pi.here ∨
    (∃ q : SPos, p.isPrefixOf q = true ∧ ∃ x, n = binderName x q) ∨
    (∃ q ∈ fnPositions fn, n ∈ countedCaptures q) := by
  unfold bindingRoots at root
  rcases List.mem_append.mp root with param | localName
  · left
    unfold posInfo at info
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
    apply List.mem_append_left
    apply List.mem_append_left
    change n ∈ scopeOfPoint fn p 0
    apply List.mem_append_right
    unfold rootsBefore
    refine List.mem_map.mpr ⟨(n, n), ?_, rfl⟩
    exact FormsProof.scope_keeps _ _ _ _ _ _ (List.mem_map.mpr ⟨n, List.mem_reverse.mpr param, rfl⟩)
  obtain ⟨q, hq, atName⟩ := List.mem_flatMap.mp localName
  cases atQ : stmtAt fn.body q with
  | none => rw [atQ] at atName; cases atName
  | some t =>
    rw [atQ] at atName
    have external : n ∈ (if p.isPrefixOf q then [] else (bindsAfter t).map (binderName · q)) ++
        (List.range (blocksOf t).length).flatMap (fun k =>
          if p.isPrefixOf (q ++ [k]) then [] else (bindsIn t k).map (binderName · (q ++ [k]))) →
        n ∈ namesOutside fn p pi.here := by
      intro mem
      apply List.mem_append_left
      apply List.mem_append_right
      unfold boundOutside
      exact List.mem_flatMap.mpr ⟨q, hq, by rw [atQ]; exact mem⟩
    rcases List.mem_append.mp atName with declared | captures
    · rcases List.mem_append.mp declared with after | block
      · cases inside : p.isPrefixOf q with
        | false => exact .inl (external (List.mem_append_left _ (by simpa [inside] using after)))
        | true =>
          obtain ⟨x, _, eq⟩ := List.mem_map.mp after
          exact .inr (.inl ⟨q, inside, x, eq.symm⟩)
      · obtain ⟨k, hk, bound⟩ := List.mem_flatMap.mp block
        cases inside : p.isPrefixOf (q ++ [k]) with
        | false =>
          exact .inl (external (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, hk, by simpa [inside] using bound⟩)))
        | true =>
          obtain ⟨x, _, eq⟩ := List.mem_map.mp bound
          exact .inr (.inl ⟨q ++ [k], inside, x, eq.symm⟩)
    · split at captures
      · exact .inr (.inr ⟨q, hq, captures⟩)
      · cases captures

#print axioms bindingOrigin
#print axioms firstOutside
#print axioms InScope.owned

end Kernel.DescribeProof.MemberStacks
