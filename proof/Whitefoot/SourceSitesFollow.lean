import Whitefoot.SourceSitesFormed
import Whitefoot.SourceStarts

/-!
# Control goes from one member of a site to the next at once

`sitesOf` extends a run of statements only to one that the statement before it
is followed by at once, so no join stands between two members of a site it
derives, and permits no site with a member that waits, so no statement of a
member starts a context (`sitesFollow_of_sitesOf`). `SitesFollow` states both
of any code, since a code may list any sites and a join a site steps over is
never made (`Fixtures/JoinsDefined.lean`).
-/

namespace Kernel

private theorem foldl_keeps {A B : Type} {K : B → Prop} {f : B → A → B} (step : ∀ b a, K b → K (f b a)) :
    ∀ (l : List A) (b : B), K b → K (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_keeps step l (f b a) (step b a h)

/-- Member `k` of a site, by its position. -/
def SourceSite.member (s : SourceSite) (k : Nat) : SPos := s.first.dropLast ++ [s.first.getLast?.getD 0 + k]

/-- Each member of a run is followed at once by the next: control goes from
one to the other with nothing between them, so no join of an earlier start
stands there [WAIT-3, PAR-1]. A site across a join would leave the start
unjoined, since the site goes on past the join's point. And no statement of a
member starts a context, which waits [WAIT-1]: the member's own activation
would owe its join. -/
structure SitesFollow (c : SiteCode) : Prop where
  next : ∀ s ∈ c.sites, ∀ f, c.base.source.fn? s.fn = some f →
    ∀ j, j + 1 < s.count → following f.body (s.member j) = some (s.member (j + 1), 0)
  startless : ∀ w, c.hasMember w = true → ∀ f, c.base.source.fn? w.fn = some f → ∀ p t, w.region <+: p →
    stmtAt f.body p = some t → spawnBinding? t = none ∧ spawnStatement? t = none

private theorem runLength_follows (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (b : SPos) (i len : Nat) :
    ∀ j, j + 1 < runLength prm src f outer b i len →
      following f.body (b ++ [i + j]) = some (b ++ [i + (j + 1)], 0) := by
  unfold runLength
  refine foldl_keeps (K := fun k => ∀ j, j + 1 < k →
    following f.body (b ++ [i + j]) = some (b ++ [i + (j + 1)], 0)) ?_ _ _ (fun j h => by omega)
  intro best count before
  dsimp only
  split
  · rename_i longer
    simp only [Bool.and_eq_true, beq_iff_eq] at longer
    obtain ⟨⟨⟨next, goes⟩, _⟩, _⟩ := longer
    intro j h
    by_cases inner : j + 1 < best
    · exact before j inner
    · by_cases first : best = 0
      · omega
      · have last : j = best - 1 := by omega
        subst last
        rw [show i + (best - 1) = i + best - 1 by omega, show i + (best - 1 + 1) = i + best by omega]
        exact goes
  · exact before

/-- A site of function `f` whose members follow each other. -/
private def FollowsIn (f : SourceFn) (s : SourceSite) : Prop :=
  s.fn = f.name ∧ ∀ j, j + 1 < s.count → following f.body (s.member j) = some (s.member (j + 1), 0)

private theorem blockSites_follow (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember)
    (b : SPos) (len : Nat) :
    ∀ (fuel i : Nat), ∀ s ∈ blockSites prm src f outer b len fuel i, FollowsIn f s
  | 0, _, s, h => by simp [blockSites] at h
  | fuel + 1, i, s, h => by
    simp only [blockSites] at h
    split at h
    · simp at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · refine ⟨rfl, fun j more => ?_⟩
          have goes := runLength_follows prm src f outer b i len j more
          simpa only [SourceSite.member, List.dropLast_concat, List.getLast?_concat, Option.getD_some] using goes
        · exact blockSites_follow prm src f outer b len fuel _ s h
      · exact blockSites_follow prm src f outer b len fuel _ s h

private theorem loopSite_follows (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (q : SPos) :
    ∀ s ∈ loopSite prm src f outer q, FollowsIn f s := by
  intro s h
  unfold loopSite at h
  split at h
  · dsimp only at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      refine ⟨rfl, fun j more => ?_⟩
      have more : j + 1 < 1 := more
      omega
    · simp at h
  · simp at h

private theorem sitesIn_follow (prm : RowParams) (src : Source) (f : SourceFn) :
    ∀ (fuel : Nat) (outer : List SoloMember) (b : SPos), ∀ s ∈ sitesIn prm src f fuel outer b, FollowsIn f s
  | 0, _, _, s, h => by simp [sitesIn] at h
  | fuel + 1, outer, b, s, h => by
    unfold sitesIn at h
    split at h
    · simp at h
    · dsimp only at h
      rcases List.mem_append.mp h with h | h
      · exact blockSites_follow _ _ _ _ _ _ _ _ s h
      · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h | h
        · exact loopSite_follows _ _ _ _ _ s h
        · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
          exact sitesIn_follow prm src f fuel _ _ s h

/-! ## No member starts a context -/

/-- A statement that starts a context holds the marked call of its own. -/
private theorem starts_own {t : Tree} (h : spawnBinding? t ≠ none ∨ spawnStatement? t ≠ none) :
    ∃ ck, Tree.node "call" ck ∈ t.stmt.own ∧ hasLeaf ck "spawn" = true := by
  rcases h with h | h
  · obtain ⟨⟨x, ck⟩, start⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨a, y, b, c, shape, _, _, marked⟩ := SourceStarts.binding_shape start
    have rhs : SourceStarts.Below 1 t.stmt (.node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]) :=
      (SourceStarts.Below.refl _).kid (by rw [shape]; simp [SourceStarts.letCall, Tree.kids]) (by simp [Tree.prod])
        (.inl (by rw [shape]; simp [SourceStarts.letCall, Tree.prod]))
    have expr : SourceStarts.Below 2 t.stmt (.node "expr" [.node "call" ck]) :=
      rhs.kid (by simp [Tree.kids]) (by simp [Tree.prod]) (.inl (by simp [Tree.prod]))
    have call : SourceStarts.Below 3 t.stmt (.node "call" ck) :=
      expr.kid (by simp [Tree.kids]) (by simp [Tree.prod]) (.inl (by simp [Tree.prod]))
    exact ⟨ck, call.own (by omega), marked⟩
  · obtain ⟨ck, start⟩ := Option.ne_none_iff_exists'.mp h
    unfold spawnStatement? at start
    dsimp only at start
    split at start
    · cases start
    · rename_i kind
      have kind : t.stmt.prod = "expr_stmt" := by simpa using kind
      split at start
      · rename_i kids
        split at start
        · rename_i marked
          cases start
          exact ⟨ck, ((SourceStarts.Below.refl t.stmt).kid (by rw [kids]; exact List.mem_cons_self)
            (by simp [Tree.prod]) (.inl (by simp [kind]))).own (by omega), marked⟩
        · cases start
      · cases start

/-- What a member's view judges holds each own node of a statement in it. -/
private theorem node_of_own {c : MemberCtx} {p : SPos} {t n : Tree} (inside : c.member.region <+: p)
    (at' : stmtAt c.f.body p = some t) (own : n ∈ t.stmt.own) : (p, n) ∈ c.nodes := by
  have at_ : p ∈ c.member.positions c.f :=
    List.mem_filter.mpr ⟨mem_bodyPositions at', List.isPrefixOf_iff_prefix.mpr inside⟩
  refine List.mem_flatMap.mpr ⟨p, at_, ?_⟩
  have here : c.stmt? p = some t.stmt := by
    unfold MemberCtx.stmt?
    rw [at']
    rfl
  rw [here]
  exact List.mem_map.mpr ⟨_, own, rfl⟩

/-- No statement of a member that does not wait is atomic. -/
private theorem waits_atomless {c : MemberCtx} (quiet : c.waits = false) {p : SPos} {t : Tree}
    (inside : c.member.region <+: p) (at' : stmtAt c.f.body p = some t) : t.stmt.prod ≠ "atomic_stmt" := by
  intro atomic
  have node := node_of_own inside at' ((SourceStarts.Below.refl t.stmt).own (by omega))
  unfold MemberCtx.waits at quiet
  have this := List.any_eq_false.mp (Bool.or_eq_false_iff.mp quiet).1 _ node
  simp [atomic] at this

/-- No statement of a member that does not wait starts a context. -/
private theorem waits_startless {c : MemberCtx} (quiet : c.waits = false) {p : SPos} {t : Tree}
    (inside : c.member.region <+: p) (at' : stmtAt c.f.body p = some t) :
    spawnBinding? t = none ∧ spawnStatement? t = none := by
  have none_ : ∀ ck, Tree.node "call" ck ∈ t.stmt.own → hasLeaf ck "spawn" = true → False := by
    intro ck own marked
    have node : (p, Tree.node "call" ck) ∈ c.nodes := node_of_own inside at' own
    unfold MemberCtx.waits at quiet
    have nodes := (Bool.or_eq_false_iff.mp quiet).1
    have this := List.any_eq_false.mp nodes _ node
    simp [Tree.prod, Tree.kids, marked] at this
  constructor
  · cases found : spawnBinding? t with
    | none => rfl
    | some r =>
      obtain ⟨ck, own, marked⟩ := starts_own (t := t) (.inl (by rw [found]; simp))
      exact (none_ ck own marked).elim
  · cases found : spawnStatement? t with
    | none => rfl
    | some r =>
      obtain ⟨ck, own, marked⟩ := starts_own (t := t) (.inr (by rw [found]; simp))
      exact (none_ ck own marked).elim

/-- A member's view waits where the member does. -/
private theorem memberOf_waits {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {v : Member SitePlace × Bool} (h : memberOf prm src f outer m = some v) :
    (MemberCtx.of prm src f outer m).waits = v.1.mayWait := by
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- No member of a permitted site, as its views are read, waits. -/
private theorem permitted_quiet {prm : RowParams} {src : Source} {s : SourceSite}
    (ok : sitePermitted prm src s = true) {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember}
    (hm : m ∈ s.solo) : (MemberCtx.of prm src f s.outer m).waits = false := by
  unfold sitePermitted SourceSite.members at ok
  rw [fn] at ok
  dsimp only at ok
  cases views : s.solo.mapM (memberOf prm src f s.outer) with
  | none =>
    rw [views] at ok
    cases ok
  | some ms =>
    rw [views] at ok
    obtain ⟨v, hv, view⟩ := (mapM_some_each views).2 m hm
    have quiet := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 v hv
    have quiet : v.1.mayWait = false := by
      have := (Bool.and_eq_true_iff.mp quiet).1
      simpa using this
    exact (memberOf_waits view).trans quiet

/-- No member of a site a source's code derives waits [PAR-1, PAR-2]. -/
private theorem member_quiet (base : SourceCodeK) {w : MemberAt} (hw : (siteCodeOf base).hasMember w = true)
    {f : SourceFn} (fn : base.source.fn? w.fn = some f) :
    ∃ outer m, SoloMember.region m = w.region ∧ (MemberCtx.of base.params base.source f outer m).waits = false := by
  unfold SiteCode.hasMember at hw
  rcases Bool.or_eq_true_iff.mp hw with run | loop
  · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at at_
    obtain ⟨⟨name, form⟩, here⟩ := at_
    refine ⟨_, .statement s.first w.region, rfl,
      permitted_quiet (sitesOf_derived (show s ∈ sitesOf base.params base.source from hs)).1
        (by rw [name]; exact fn) ?_⟩
    unfold SourceSite.solo
    rw [form]
    exact List.mem_map.mpr ⟨_, here, rfl⟩
  · obtain ⟨last, loop⟩ := Bool.and_eq_true_iff.mp loop
    have last : w.region.getLast? = some 0 := by simpa using last
    obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp loop
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
    obtain ⟨⟨name, form⟩, first⟩ := at_
    have region : s.first ++ [0] = w.region := by
      obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [first, eq, List.dropLast_concat]
    refine ⟨_, .iteration s.first, region,
      permitted_quiet (sitesOf_derived (show s ∈ sitesOf base.params base.source from hs)).1
        (by rw [name]; exact fn) ?_⟩
    unfold SourceSite.solo
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified => exact List.mem_singleton.mpr rfl

/-- No statement of a member of a derived site is atomic: an atomic statement
is a waiting step [WAIT-1]. So no atomic statement completes while a member
runs statements of its own, which is what the validity of a reference the
member bound asks (`refValid_asSource`). -/
theorem member_atomless (base : SourceCodeK) {w : MemberAt} (hw : (siteCodeOf base).hasMember w = true)
    {f : SourceFn} (fn : base.source.fn? w.fn = some f) {p : SPos} {t : Tree} (inside : w.region <+: p)
    (at' : stmtAt f.body p = some t) : t.stmt.prod ≠ "atomic_stmt" := by
  obtain ⟨outer, m, region, quiet⟩ := member_quiet base hw fn
  rw [← region] at inside
  exact waits_atomless quiet inside at'

/-- The sites a source's code derives hold no join between two members, and no
member of one starts a context. -/
theorem sitesFollow_of_sitesOf (base : SourceCodeK) : SitesFollow (siteCodeOf base) := by
  constructor
  · intro s hs f fn
    have hs : s ∈ sitesOf base.params base.source := hs
    unfold sitesOf at hs
    obtain ⟨g, mem, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨g', _, found⟩ := List.mem_filterMap.mp mem
    obtain ⟨name, goes⟩ := sitesIn_follow _ _ _ _ _ _ s hs
    have same : g.name = g'.name := by simpa using List.find?_some (p := fun x : SourceFn => x.name == g'.name) found
    have fn : base.source.fn? s.fn = some f := fn
    rw [name, same, found] at fn
    cases fn
    exact goes
  · intro w hw f fn p t inside at'
    obtain ⟨outer, m, region, quiet⟩ := member_quiet base hw fn
    rw [← region] at inside
    exact waits_startless quiet inside at'

end Kernel
