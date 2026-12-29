import Whitefoot.CellStatements

namespace Kernel.MemberEntry

/-- A forbidden use of a saved value adds a read with onlyOld false,
even if the use no longer mentions the original binding. -/
private theorem noMisuse (x : MemberCtx) (bindings : x.through = false)
    (distinct : x.cells.Nodup) {i : Nat} (listed : i < x.cells.length)
    (all : ∀ a ∈ x.view.accesses, a.use.cell? = some i → a.use.accumulates = true)
    (p : SPos) (here : p ∈ x.member.positions x.f) (t : Tree) (stmt : x.stmt? p = some t) :
    x.misuses p t i = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have mem : x.otherRead x.cells[i] ∈ x.view.accesses := by
    refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, here, ?_⟩))
    rw [MemberCtx.statementAccesses, stmt]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(x.cells[i], i),
      List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem listed), bad⟩, rfl⟩))
  have least : x.cells.findIdx? (· == x.cells[i]) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨listed, beq_self_eq_true _, fun j lt => ?_⟩
    intro same
    exact List.pairwise_iff_getElem.mp distinct j i _ listed lt (beq_iff_eq.mp same)
  have cell : x.cellOf (x.cellPlace x.cells[i]) = some i := by
    unfold MemberCtx.cellOf MemberCtx.cellPlace MemberCtx.cellRoot
    simp only [bindings, Bool.false_eq_true, ite_false]
    exact least
  have use : (x.otherRead x.cells[i]).use = .cellRead i false := by
    show ((x.cellOf (x.cellPlace x.cells[i])).map fun j => MemberCtx.otherUse j Use.read).getD Use.read = _
    rw [cell]
    rfl
  have yes := all _ mem (by rw [use]; rfl)
  rw [use] at yes
  cases yes

theorem oldRead {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    {i : Nat} (listed : i < (s.cells prm src).length)
    {p : SPos} (here : p ∈ m.positions f) {a : FootAccess SitePlace} {old : Bool}
    (read : a ∈ (s.ctx prm src f m).statementAccesses p) (use : a.use = .cellRead i old) :
    old = true ∧ ∀ q ∈ m.positions f, ∀ t, (s.ctx prm src f m).stmt? q = some t →
      (s.ctx prm src f m).misuses q t i = false := by
  have all := sitesOf_accumulates site fn member listed
  have ok := all a (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, here, read⟩))) (by rw [use]; rfl)
  rw [use] at ok
  exact ⟨ok, noMisuse (s.ctx prm src f m) rfl (s.cells_distinct prm src)
    (by show i < ((s.cells prm src).map (·.root)).length; rw [List.length_map]; exact listed) all⟩

#print axioms oldRead

end Kernel.MemberEntry
