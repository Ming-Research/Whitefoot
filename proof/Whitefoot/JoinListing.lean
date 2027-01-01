module

public import Whitefoot.CellStatements
public import Whitefoot.SiteNesting

/-!
# What is told of the join of a site inside a member [PAR-1, WAIT-2]

Where a derived site is launched in a member of another, the statement the member
executes until the join is told an access of each scalar cell that the join
combines, whether or not a member of the inner site contributed (`joined_listed`):
a write where that is by an operation, and a read where it is by a mark, whose join
writes only where a member marked its copy.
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

/-- Whether a cell is accumulated by an operation, whose join writes it always. -/
def SiteCell.combines (d : SiteCell) : Prop := ∃ o t, d.how = .op o t

/-- Where the member records an inner site, an access is told of each cell its join
combines, a write where that is by an operation. A write listed covers the join's
reads too. -/
theorem MemberCtx.joinAccesses_cell {prm : RowParams} {src : Source} {x : MemberCtx} {s : SourceSite}
    (record : s.asInner prm src ∈ x.within) {d : SiteCell} (cell : d ∈ s.cells prm src) :
    ∃ a ∈ x.joinAccesses s.first, (d.combines → a.use.writes = true) ∧ a.place = some (x.joinPlace s d.root) ∧
      a.own = x.inner.contains d.root := by
  have each : ∀ key, (d.root, key) ∈ (s.asInner prm src).joins →
      ∀ a ∈ x.joinAccess (s.asInner prm src) d.root key, a ∈ x.joinAccesses s.first := fun key joined a told =>
    List.mem_flatMap.mpr ⟨s.asInner prm src, List.mem_filter.mpr ⟨record, beq_iff_eq.mpr rfl⟩,
      List.mem_flatMap.mpr ⟨_, joined, told⟩⟩
  cases how : d.how with
  | op o t =>
    have joined : (d.root, some d.how.key) ∈ (s.asInner prm src).joins := List.mem_map.mpr ⟨d, cell, by simp [how]⟩
    refine ⟨_, each _ joined _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ => ?_, rfl, rfl⟩
    show (((x.cellOf { place := ⟨.binding d.root, []⟩, ty := x.tys.lookup d.root }).map fun i =>
      Use.opWrite i d.how.key true true).getD .write).writes = true
    cases x.cellOf { place := ⟨.binding d.root, []⟩, ty := x.tys.lookup d.root } <;> rfl
  | mark v =>
    have joined : (d.root, none) ∈ (s.asInner prm src).joins := List.mem_map.mpr ⟨d, cell, by simp [how]⟩
    refine ⟨_, each _ joined _ List.mem_cons_self, fun ⟨_, _, op⟩ => ?_, rfl, rfl⟩
    rw [how] at op
    cases op

/-- The first statement of a site in a member's region is one of the member's. -/
private theorem joined_stands {prm : RowParams} {src : Source} {g s : SourceSite} {m : SoloMember} {f : SourceFn}
    {t : Tree} (stands : stmtAt f.body s.first = some t) (pre : m.region <+: s.first) :
    s.first ∈ m.positions f ∧ (g.ctx prm src f m).stmt? s.first = some t.stmt := by
  refine ⟨List.mem_filter.mpr ⟨mem_bodyPositions stands, List.isPrefixOf_iff_prefix.mpr pre⟩, ?_⟩
  show (stmtAt f.body s.first).map (·.stmt) = some t.stmt
  rw [stands]
  rfl

/-- The access told where a derived site is launched in a member of another, of a
cell its join combines. -/
theorem joined_listed {base : SourceCodeK} {g s : SourceSite} (hg : g ∈ sitesOf base.params base.source)
    (same : g.fn = s.fn) {m : SoloMember} (mem : m ∈ g.solo) (pre : m.region <+: s.first)
    (proper : s.form = .run → m.region ≠ s.first) {pt : SourcePt} (here : (siteCodeOf base).siteAt pt = some s)
    {f : SourceFn} {t : Tree} (stands : stmtAt f.body s.first = some t) {d : SiteCell}
    (cell : d ∈ s.cells base.params base.source) :
    ∃ a ∈ (siteCodeOf base).tells (g.ctx base.params base.source f m) pt, (d.combines → a.use.writes = true) ∧
      a.place = some ((g.ctx base.params base.source f m).joinPlace s d.root) ∧
      a.own = (declaredInside m f).contains d.root := by
  have hs : s ∈ sitesOf base.params base.source := List.mem_of_find?_eq_some here
  obtain ⟨_, record⟩ := sitesOf_inner hg hs same mem pre proper
  have count : s.form = .run → 0 < s.count := by
    intro run
    rcases (sitesOf_derived hs).2 with ⟨_, two, _⟩ | ⟨no, _⟩
    · omega
    · exact (no run).elim
  obtain ⟨at_, stmt⟩ := joined_stands stands pre (g := g) (prm := base.params) (src := base.source)
  obtain ⟨a, told, writes, place, own⟩ := (g.ctx base.params base.source f m).joinAccesses_cell
    (prm := base.params) (src := base.source) record cell
  exact ⟨a, SiteCode.tells_join here at_ (SourceSite.first_region (sitesOf_first hs) count) stmt told,
    writes, place, own⟩

/-- The member's view lists that access too, wherever it is read. -/
theorem joined_viewed {base : SourceCodeK} {g s : SourceSite} (hg : g ∈ sitesOf base.params base.source)
    (hs : s ∈ sitesOf base.params base.source) (same : g.fn = s.fn) {m : SoloMember} (mem : m ∈ g.solo)
    (pre : m.region <+: s.first) (proper : s.form = .run → m.region ≠ s.first) {f : SourceFn} {t : Tree}
    (stands : stmtAt f.body s.first = some t) {d : SiteCell} (cell : d ∈ s.cells base.params base.source) :
    ∃ a ∈ (g.ctx base.params base.source f m).view.accesses,
      a.place = some ((g.ctx base.params base.source f m).joinPlace s d.root) := by
  obtain ⟨_, record⟩ := sitesOf_inner hg hs same mem pre proper
  obtain ⟨at_, stmt⟩ := joined_stands stands pre (g := g) (prm := base.params) (src := base.source)
  obtain ⟨a, told, _, place, _⟩ := (g.ctx base.params base.source f m).joinAccesses_cell
    (prm := base.params) (src := base.source) record cell
  refine ⟨a, List.mem_append_left _ (List.mem_flatMap.mpr ⟨s.first, at_, ?_⟩), place⟩
  unfold MemberCtx.statementAccesses
  rw [stmt]
  exact List.mem_append_right _ (List.mem_append_right _ told)

#print axioms joined_listed
#print axioms joined_viewed

end Kernel
