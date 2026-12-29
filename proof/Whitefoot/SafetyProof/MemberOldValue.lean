import Whitefoot.SafetyProof.MemberOperands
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

open CallProof

/-- The first matching copy is the cell of the statement's read. A
loop uses its single static view for every dynamic member number. -/
theorem firstOld {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {dest : Place} {next : Held → Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) s events)
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)
    {i : Nat} {identity : Owned} {combine : Owned → Owned → Owned}
    (cell : cs[i]? = some ⟨dest,.op identity combine,none⟩)
    (hit : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i))
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (derived : site ∈ sitesOf code.code.base.params code.code.base.source)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    {read : FootAccess SitePlace} {old : Bool}
    (told : read ∈ code.code.tells (site.ctx code.code.base.params code.code.base.source fn m) f.point)
    (kind : read.use = .cellRead i old) :
    s.get? (child.reached dest) = some (.owned identity) ∧
    ({kind := .read, place := child.reached dest} : Access).admitted child.reach.holding = true ∧
    old = true ∧ ∀ pos ∈ m.positions fn, ∀ t,
      (site.ctx code.code.base.params code.code.base.source fn m).stmt? pos = some t →
      (site.ctx code.code.base.params code.code.base.source fn m).misuses pos t i = false := by
  obtain ⟨n,cl,atCell,_,dst,_,_,get⟩ := firstHit L batch lookup path dest kept hit
  have eq : i = n := Segments.copyRoot_inj (congrArg Place.root dst)
  subst n
  have cellEq := Option.some.inj (atCell.symm.trans cell)
  subst cl
  have below : (dest : CellPlaces).below dest = some [] := by
    simp [CellPlaces.below, ov_covers_refl]
  rw [below] at get
  refine ⟨get, firstAdmission L lookup ⟨.read,dest,false,false⟩ ?_, ?_⟩
  · intro miss
    exact absurd (miss.symm.trans hit) (by simp)
  · obtain ⟨actual,here,_,cells,_⟩ := batch.source
    have same := Option.some.inj (here.symm.trans atSite)
    subst actual
    have listed := (List.getElem?_eq_some_iff.mp cell).1
    rw [cells, SourceSite.launchCells, List.length_map] at listed
    have point := (firstFrame (f := f) L batch lookup (by rw [top]; rfl)).1
    rw [point] at told
    obtain ⟨pos,position,readAt,_⟩ := SiteCode.tells_accesses told
    exact oldRead derived found (List.mem_of_getElem? member) listed position readAt kind

#print axioms firstOld

end Kernel.MemberEntry
