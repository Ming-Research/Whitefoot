import Whitefoot.CallProof.MemberHit

/-! # Reading a contribution in the view of one launch [PAR-1, EXEC-5] -/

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

end Kernel.CallProof
