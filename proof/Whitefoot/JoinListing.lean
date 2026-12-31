module

public import Whitefoot.CellStatements
public import Whitefoot.SiteNesting

/-!
# What is told of the join of a site inside a member [PAR-1, WAIT-2]

Where a derived site is launched in a member of another, the statement the member
executes until the join is told the read and the write that the join makes of each
scalar cell it combines by an operation (`joined_listed`). It is told whether or
not a member of the inner site contributed. A mark's join is told no access of its
own: only a member that marked its copy makes it write.
-/

@[expose] public section


namespace Kernel

/-- A site begins at one of its own statements. -/
theorem SourceSite.first_region {s : SourceSite} (placed : SiteNesting.Placed s) (some_ : s.form = .run → 0 < s.count) :
    s.first ∈ s.regions := by
  unfold SourceSite.regions
  cases form : s.form with
  | run =>
    obtain ⟨c, j, at_, _⟩ := placed
    refine List.mem_map.mpr ⟨0, List.mem_range.mpr (some_ form), ?_⟩
    show s.first.dropLast ++ [s.first.getLast?.getD 0 + 0] = s.first
    rw [at_, List.dropLast_concat, List.getLast?_concat, Option.getD_some, Nat.add_zero]
  | loop | certified => exact List.mem_cons_self

theorem SiteCode.launching_site {c : SiteCode} {pt : SourcePt} {s : SourceSite} (here : c.siteAt pt = some s) :
    c.launching? pt = some s := by
  unfold SiteCode.launching?
  rw [here]
  rfl

/-- An access told of a join is told at the launch of its site. -/
theorem SiteCode.tells_join {c : SiteCode} {x : MemberCtx} {pt : SourcePt} {s : SourceSite}
    (here : c.siteAt pt = some s) (at_ : s.first ∈ x.member.positions x.f) (region : s.first ∈ s.regions) {t : Tree}
    (stmt : x.stmt? s.first = some t) {a : FootAccess SitePlace} (told : a ∈ x.joinAccesses s.first) :
    a ∈ c.tells x pt := by
  unfold SiteCode.tells
  rw [SiteCode.launching_site here]
  refine List.mem_flatMap.mpr ⟨s.first, List.mem_filter.mpr ⟨at_, List.any_eq_true.mpr
    ⟨s.first, region, List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)⟩⟩, ?_⟩
  unfold MemberCtx.statementAccesses
  rw [stmt]
  exact List.mem_append_right _ (List.mem_append_right _ told)

theorem SiteCode.touches_launch {c : SiteCode} {f : SourceFn} {pt : SourcePt} {s : SourceSite}
    (here : c.siteAt pt = some s) (ready : s.ready f pt = true) : c.touches f pt = true := by
  unfold SiteCode.touches
  rw [SiteCode.launching_site here, here]
  exact ready

/-- The place a join's access is told of, the binding `r` whole. -/
def MemberCtx.joinPlace (x : MemberCtx) (s : SourceSite) (r : String) : SitePlace :=
  { x.name s.first { place := ⟨.binding r, []⟩, ty := x.tys.lookup r } with path := s.outer }

/-- Where the member records an inner site, a write is told of each cell its join
combines by an operation. A write listed covers the join's read too. -/
theorem MemberCtx.joinAccesses_write {prm : RowParams} {src : Source} {x : MemberCtx} {s : SourceSite}
    (record : s.asInner prm src ∈ x.within) {d : SiteCell} (cell : d ∈ s.cells prm src) {o : Op} {t : CellTy}
    (op : d.how = .op o t) :
    ∃ a ∈ x.joinAccesses s.first, a.use.writes = true ∧ a.place = some (x.joinPlace s d.root) ∧
      a.own = x.inner.contains d.root := by
  have joined : (d.root, d.how.key) ∈ (s.asInner prm src).joins :=
    List.mem_filterMap.mpr ⟨d, cell, by simp [op]⟩
  have each : ∀ a ∈ x.joinAccess (s.asInner prm src) d.root d.how.key, a ∈ x.joinAccesses s.first := fun a told =>
    List.mem_flatMap.mpr ⟨s.asInner prm src, List.mem_filter.mpr ⟨record, beq_iff_eq.mpr rfl⟩,
      List.mem_flatMap.mpr ⟨_, joined, told⟩⟩
  refine ⟨_, each _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, rfl, rfl⟩
  show (((x.cellOf { place := ⟨.binding d.root, []⟩, ty := x.tys.lookup d.root }).map fun i =>
    Use.opWrite i d.how.key true true).getD .write).writes = true
  cases x.cellOf { place := ⟨.binding d.root, []⟩, ty := x.tys.lookup d.root } <;> rfl

/-- The write told where a derived site is launched in a member of another, of a
cell its join combines by an operation. -/
theorem joined_listed {base : SourceCodeK} {g s : SourceSite} (hg : g ∈ sitesOf base.params base.source)
    (same : g.fn = s.fn) {m : SoloMember} (mem : m ∈ g.solo) (pre : m.region <+: s.first)
    (proper : s.form = .run → m.region ≠ s.first) {pt : SourcePt} (here : (siteCodeOf base).siteAt pt = some s)
    {f : SourceFn} {t : Tree} (stands : stmtAt f.body s.first = some t) {d : SiteCell}
    (cell : d ∈ s.cells base.params base.source) {o : Op} {ty : CellTy} (op : d.how = .op o ty) :
    ∃ a ∈ (siteCodeOf base).tells (g.ctx base.params base.source f m) pt, a.use.writes = true ∧
      a.place = some ((g.ctx base.params base.source f m).joinPlace s d.root) ∧
      a.own = (declaredInside m f).contains d.root := by
  have hs : s ∈ sitesOf base.params base.source := List.mem_of_find?_eq_some here
  obtain ⟨_, record⟩ := sitesOf_inner hg hs same mem pre proper
  have count : s.form = .run → 0 < s.count := by
    intro run
    rcases (sitesOf_derived hs).2 with ⟨_, two, _⟩ | ⟨no, _⟩
    · omega
    · exact (no run).elim
  have at_ : s.first ∈ m.positions f :=
    List.mem_filter.mpr ⟨mem_bodyPositions stands, List.isPrefixOf_iff_prefix.mpr pre⟩
  have stmt : (g.ctx base.params base.source f m).stmt? s.first = some t.stmt := by
    show (stmtAt f.body s.first).map (·.stmt) = some t.stmt
    rw [stands]
    rfl
  obtain ⟨a, told, writes, place, own⟩ := (g.ctx base.params base.source f m).joinAccesses_write
    (prm := base.params) (src := base.source) record cell op
  exact ⟨a, SiteCode.tells_join here at_ (SourceSite.first_region (sitesOf_first hs) count) stmt told,
    writes, place, own⟩

#print axioms joined_listed

end Kernel
