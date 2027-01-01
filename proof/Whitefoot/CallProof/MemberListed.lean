module

public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.CallProof.RowPaths

/-! # Reading a contribution in the view of one launch [PAR-1, EXEC-5] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {view : LaunchReading SourcePt Q T}
  {m end_ : Machine SourcePt} {g : Frame SourcePt} {y : StrandId} {k : MemberKey}
  {q : Q} {u : FootAccess Q} {loc : Loc T} {v : Valuation} {sel : Sel}

/-- One resolved contribution, read with one valuation. Keep the
successful selection even for an empty range. Neither a trace event
nor the place of an actual access is part of this witness. -/
structure ListedSelection (view : LaunchReading SourcePt Q T) (m : Machine SourcePt)
    (g : Frame SourcePt) (index : Nat) (u : FootAccess Q) (q : Q) (loc : Loc T)
    (v : Valuation) (sel : Sel) : Prop where
  mem : u ∈ ((view.views g.point).member index).accesses
  external : u.own = false
  resolved : u.place = some q
  named : view.loc g.point q = some loc
  value : view.value m g index q v
  stands : view.Stands m g v loc.duringCall
  selected : loc.duringCall.select (view.cells g.point) v (view.store m g) g.act (view.targets m g) = some sel

namespace ListedSelection

variable {i : Nat}

theorem place (H : ListedSelection view m g i u q loc v sel) {z : Place} (hz : z ∈ sel.reach) :
    launchDenotes view m g i q (view.place g.point g.act z) :=
  ⟨⟨u, H.mem, H.resolved⟩, loc, v, H.named, H.value, H.stands, sel, H.selected, z, hz, rfl⟩

/-- A descriptor read and the elements it locates use exactly the
same launch and offsets. If the selection is empty only the first
conclusion is needed. -/
theorem word (H : ListedSelection view m g i u q loc v sel) {wl : Loc T} {w : Place}
    (mem : wl ∈ loc.duringCall.positionReads (view.cells g.point))
    (seen : view.Selects m g v wl w) :
    (launchDenotes view m g).words i q w ∧
      ∀ z ∈ sel.reach, (launchDenotes view m g).found i q (view.place g.point g.act z) w := by
  have reads : view.Reads m g v loc.duringCall w := ⟨⟨sel, H.selected⟩, wl, mem, seen⟩
  have lists : (view.views g.point).Lists i q := ⟨u, H.mem, H.resolved⟩
  exact ⟨⟨lists, loc, v, H.named, H.value, H.stands, reads⟩,
    fun z hz => ⟨lists, loc, v, H.named, H.value, H.stands, ⟨sel, H.selected, z, hz, rfl⟩, reads⟩⟩

/-- A data access retains its mode. Only a read may instead use a
position word. The caller supplies the matching position path, not
just a successful walk to some descriptor. -/
theorem listed (H : ListedSelection view m g k.index u q loc v sel) {a : Access}
    (outside : ∀ z l, (z, l) ∈ end_.members → l.origin = k.origin → l.site = k.site → ¬ OwnRoot z a.place.root)
    (ordinary : u.use.cell? = none) (writable : a.place.root.immutableB = false)
    (mode : a.writes = true → u.use.writes = true)
    (hit : (∃ z ∈ sel.reach, (view.place g.point g.act z).covers a.place = true) ∨
      a.writes = false ∧ ∃ wl ∈ loc.duringCall.positionReads (view.cells g.point),
        ∃ ws, wl.select (view.cells g.point) v (view.store m g) g.act (view.targets m g) = some ws ∧
          ∃ z ∈ ws.reach, (view.place g.point g.act z).covers a.place = true) :
    ListedAt view.views (launchDenotes view) end_ m g y k a := by
  refine .inr ⟨outside, ?_⟩
  rw [writable]
  refine ⟨u, H.mem, H.external, mode, .inr ?_⟩
  rcases hit with ⟨z, hz, covers⟩ | ⟨read, wl, word, ws, selected, z, hz, covers⟩
  · exact .inl ⟨q, _, H.resolved, H.place hz, covers⟩
  · have seen : view.Selects m g v wl (view.place g.point g.act z) := ⟨ws, selected, z, hz, rfl⟩
    exact .inr ⟨read, q, _, H.resolved, (H.word word seen).1, covers, .inl ordinary⟩

end ListedSelection

/-- Compare the two names of the same selection, including the base
of an empty range and the number table of a keyed one. -/
def SameSelection (view : LaunchReading SourcePt Q T) (g : Frame SourcePt) (actual seen : Sel) : Prop :=
  view.place g.point g.act seen.storage = actual.storage ∧
    seen.reach.map (view.place g.point g.act) = actual.reach

/-- The member and the permission use the same offsets for this path.
Compare selections before consulting the place of any particular access. -/
structure ReadTogether (view : LaunchReading SourcePt Q T) (m : Machine SourcePt)
    (g : Frame SourcePt) (tc : TypeCells T) (val : Valuation) (targets : Nat × String → Option Sel)
    (whole loc : Loc T) (v : Valuation) (sel : Sel)
    (store : Store := m.store) (physical : Sel → Sel := id) : Prop where
  path : ∀ actual, whole.duringCall.select tc val store g.act targets = some actual →
    SameSelection view g (physical actual) sel
  words : ∀ l ∈ whole.positionReads tc, ∀ actual,
    l.duringCall.select tc val store g.act targets = some actual →
    ∃ wl ∈ loc.duringCall.positionReads (view.cells g.point),
      ∃ ws, wl.select (view.cells g.point) v (view.store m g) g.act (view.targets m g) = some ws ∧
        SameSelection view g (physical actual) ws

omit [DecidableEq T] in
theorem SameSelection.point {actual seen : Sel} (same : SameSelection view g actual seen)
    {write : Bool} {z : Place} (mem : z ∈ actual.accessed write) :
    ∃ w ∈ seen.reach, view.place g.point g.act w = z := by
  have reach : z ∈ actual.reach := accessed_less (w := false) (fun h => nomatch h) mem
  rw [← same.2] at reach
  exact List.mem_map.mp reach

theorem ListedSelection.of_selection (H : ListedSelection view m g k.index u q loc v sel)
    {tc : TypeCells T} {val : Valuation} {targets : Nat × String → Option Sel} {whole l : Loc T}
    {store : Store} {physical : Sel → Sel}
    (same : ReadTogether view m g tc val targets whole loc v sel store physical) {a : Access}
    (outside : ∀ z h, (z, h) ∈ end_.members → h.origin = k.origin → h.site = k.site → ¬ OwnRoot z a.place.root)
    (ordinary : u.use.cell? = none) (writable : a.place.root.immutableB = false)
    (mode : a.writes = true → u.use.writes = true)
    (route : l = whole ∨ a.writes = false ∧ l ∈ whole.positionReads tc)
    (hit : ∃ actual, l.duringCall.select tc val store g.act targets = some actual ∧
      ∃ z ∈ (physical actual).accessed a.writes, z.covers a.place = true) :
    ListedAt view.views (launchDenotes view) end_ m g y k a := by
  apply H.listed outside ordinary writable mode
  obtain ⟨actual, chosen, z, hz, over⟩ := hit
  rcases route with rfl | ⟨read, word⟩
  · obtain ⟨w, hw, eq⟩ := (same.path actual chosen).point hz
    exact .inl ⟨w, hw, by rw [eq]; exact over⟩
  · obtain ⟨wl, hw, ws, selected, agrees⟩ := same.words l word actual chosen
    obtain ⟨w, mem, eq⟩ := agrees.point hz
    exact .inr ⟨read, wl, hw, ws, selected, w, mem, by rw [eq]; exact over⟩

theorem ListedSelection.of_hit (H : ListedSelection view m g k.index u q loc v sel)
    {tc : TypeCells T} {val : Valuation} {targets : Nat × String → Option Sel} {whole l : Loc T}
    (same : ReadTogether view m g tc val targets whole loc v sel) {a : Access}
    (outside : ∀ z h, (z, h) ∈ end_.members → h.origin = k.origin → h.site = k.site → ¬ OwnRoot z a.place.root)
    (ordinary : u.use.cell? = none) (writable : a.place.root.immutableB = false)
    (mode : a.writes = true → u.use.writes = true)
    (route : l = whole ∨ a.writes = false ∧ l ∈ whole.positionReads tc)
    (hit : Hit tc val m.store g.act targets a.writes a.place l.duringCall) :
    ListedAt view.views (launchDenotes view) end_ m g y k a := by
  exact H.of_selection (store := m.store) (physical := id) same outside ordinary writable mode route hit

end Kernel.CallProof
