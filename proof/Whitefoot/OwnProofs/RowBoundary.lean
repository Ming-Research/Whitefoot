import Whitefoot.OwnProofs.BinderStates
import Whitefoot.OwnProofs.CallSteps
import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.RowInvalidation
import Whitefoot.OwnProofs.RowOuterEntry
import Whitefoot.OwnProofs.RowShape
import Whitefoot.OwnProofs.StateRuns
import Whitefoot.OwnProofs.StatesApart

/-!
# Part L4, block D: what a valid reference selects is counted filled (#1575)

At each event boundary of a row a reference the analysis holds valid has a
selection, and each place it selects that is a slot of a storage in the
activation, or lies strictly under a reached entry target or the open
statement's state, is among the storage's filled slots (`RowBoundarySelected`).

The boundaries are taken in the order of the node's events
(`boundary_sound`). The accesses between two boundaries carry one selection
(`Sound`): its places, its fit outside the activation and the occupancy of
its slots. A reference the event binds starts from the binding, whose places
the boundary before the event gives (`bound_sound`), and any other from the
boundary before the event.

* The fit outside the activation (`fit_kept`) is `RowKept.fit_held`'s, for the
  roots of other activations and the states no statement binding of this body
  selected when the row started (`Foreign`): a write at such a root is one the
  row covers (`state_write`). A selected place at any other root is under a
  reached entry target or in the open statement's state (`guarded`), since a
  state a valid reference selects is the open statement's or an entry
  target's, and no statement binding selects an entry target's
  (`BinderStates.binder_unnamed`).
* The occupancy (`filled_kept`) is lost only where the length of the window is
  written, which an end take alone does, and an end take keeps no reference
  under its window (`RowPop.window_noProper_selected`).

`RowSelectionKept` and `OpenStateShapedOnEntry` are premises.
-/

namespace Kernel
namespace RowBoundary

open ExitHistory ExitFacts RowHeldFit

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## Writes to an object's state -/

section Writes

/-- An end take's edits of its window are at locations of the window. -/
theorem pop_root (c : Ctx Ty) (a : AState Ty) (k : Nat) (b : RPlace Ty) (y : String) {sa : SAccess Ty}
    (mem : sa ∈ evAccesses c a k (.pop b y)) (nonread : sa.kind ≠ .read) (place : sa.place ≠ none) :
    ∀ l ∈ sa.locs, ∃ l' ∈ resolve a b, l.root = l'.root := by
  intro l hl
  simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with read | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (RowEditEvents.allRead_resolveAccesses c a b sa read) nonread
  · exact absurd rfl nonread
  · exact absurd rfl nonread
  · exact absurd rfl nonread
  · cases ht : c.body.placeTy c.tc b with
    | none => simp [ht] at place
    | some t =>
      simp only [ht] at hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact ⟨l', hl', LiveTargets.root_extend _ _⟩
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact ⟨l', hl', LiveTargets.root_extend _ _⟩
  · exact absurd rfl place

/-- A location of a writing access at an object's state goes through the
binding of an atomic statement of the body: no place an event writes is
rooted at a state, so the location is one of a valid reference. -/
theorem state_loc (d : RowContext C P Ty) {x : RowAccess d.toRowRun} {pre : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} (atEvent : x.atEvent pre e sa) (nr : x.access.kind ≠ .read) {l : Loc Ty}
    (hl : l ∈ sa.locs) {y : String} (known : l.known.root = .state y) : y ∈ d.b.atomicBinders := by
  obtain ⟨post, left, right, events, inside, _⟩ := id atEvent
  have em : e ∈ d.node.evs := by rw [events]; simp
  have mem : sa ∈ evAccesses d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  obtain ⟨_, matched, _, operand⟩ := x.positions.2 pre e sa atEvent
  have kind : x.access.kind = sa.kind := by
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
    exact matched.1.1.1
  have nonread : sa.kind ≠ .read := by rw [← kind]; exact nr
  have root : l.root = .state y := (Joins.known_root l).symm.trans known
  have held : ∀ p : RPlace Ty, (∀ z, p.root ≠ .state z) → ∀ l' ∈ resolve (d.captures pre).input p,
      l'.root = .state y → y ∈ d.b.atomicBinders := by
    intro p noState l' hl' hr
    have direct : l' = .path p → y ∈ d.b.atomicBinders := by
      rintro rfl
      exact absurd hr (noState y)
    unfold resolve at hl'
    split at hl'
    · split at hl'
      · rename_i h hh
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl'
        rw [LiveTargets.root_extend] at hr
        exact RowBinding.state_root_at (d := d) ⟨e :: post, events.symm⟩ (List.mem_of_find?_eq_some hh) hl0 y
          ((Joins.known_root l0).trans hr)
      · exact direct (List.mem_singleton.mp hl')
    · exact direct (List.mem_singleton.mp hl')
  cases hp : sa.place with
  | none =>
    obtain ⟨y0, rfl⟩ := RowKept.bound_event d.context (d.captures pre).input pre.length e sa mem hp l hl
    have bad : (SRoot.binding y0 : SRoot) = .state y := root
    cases bad
  | some p =>
    by_cases pop : ∃ b z, e = .pop b z
    · obtain ⟨b, z, rfl⟩ := pop
      obtain ⟨l', hl', same⟩ := pop_root _ _ _ b z mem nonread (by rw [hp]; simp) l hl
      exact held b (RowTail.place_not_state d.toRowRun em (p := b) (List.mem_singleton_self b)) l' hl'
        (same.symm.trans root)
    · have notPop : ∀ b z, e = .pop b z → sa.kind = .read ∨ sa.place = none :=
        fun b z eq => absurd ⟨b, z, eq⟩ pop
      have placed := RowShares.placed_event d.context (d.captures pre).input pre.length e
        (RowBinding.event_clean (d := d) events) sa mem notPop nonread p hp
      obtain ⟨evs, _, ans⟩ := RowEditAccess.event_answers events
      have measure := (ans sa mem notPop l hl).2.2.2
      obtain ⟨_, _, _, _, typed⟩ := operand p hp
      obtain ⟨t, ty, _⟩ := RowEditClass.typed_address typed nr
        (fun hw => measure (by rw [← kind]; exact hw) p hp)
      refine held p (fun z hz => ?_) l (by rw [← placed]; exact hl) root
      simp [Body.placeTy, hz] at ty

/-- What a statement binding of the body holds before an access of a node
that begins no statement it held when the row started. -/
theorem binder_start (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d.toRowRun) {y : String} (hy : y ∈ d.b.atomicBinders) {q : Place}
    (now : x.before.root? (.binding d.f.act y) = some (.ref q)) :
    d.m.store.root? (.binding d.f.act y) = some (.ref q) :=
  d.toRowRun.prefix_invariant
    (Q := fun u => u.root? (.binding d.f.act y) = some (.ref q) →
      d.m.store.root? (.binding d.f.act y) = some (.ref q)) id
    (fun w before after => before (StatesApart.binder_kept d noBegin w hy after)) _
    (Nat.le_of_lt (RowFormedStep.access_index d.toRowRun x)) x.path rfl now

/-- A write at an object's state lies under a reached entry target, or the
state is one a statement binding of the body selected when the row started. -/
theorem state_write (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d.toRowRun) (wr : x.access.writes = true) {o : ObjId}
    (root : x.access.place.root = .state o) :
    (∃ q ∈ rowHoles d.m.store d.b d.f.act [], q.covers x.access.place = true ∧
      ∃ ty, typedAt d.R.tc d.m.store (RowKept.startTy d) ty q = true) ∨
    ∃ y ∈ d.b.atomicBinders, RootPoints d.m.store d.f.act y (.state o) := by
  have nr : x.access.kind ≠ .read := by
    intro read
    simp [Access.writes, read] at wr
  obtain ⟨pre, e, sa, atEvent⟩ := x.positions.1
  obtain ⟨_, matched, _⟩ := x.positions.2 pre e sa atEvent
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp matched.2
  have hc := (Bool.and_eq_true_iff.mp hit).1
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have covered := List.all_eq_true.mp (nodeAccessesUnderRow (RowEditEvents.node_at d.toRowRun) rowsCovered) sa
    (List.mem_of_getElem? (RowAccess.static_at atEvent))
  have under : underRow d.context.tc d.context.proves d.context.body.row (sa.kind != .read) l = true :=
    List.all_eq_true.mp covered l hl
  have flag : (sa.kind != .read) = true := by
    rw [← matched.1.1.1]
    simpa using nr
  rw [flag] at under
  have nd : l.known.hasDeref = false := by
    have h := under
    unfold underRow at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  obtain ⟨r, hr, cover⟩ := rootCovers nd hc
  have same : r.root = .state o := (ov_covers_iff.mp cover).1.symm.trans root
  cases kr : l.known.root with
  | refParam z =>
    obtain ⟨en, he, _, q, hq, cq⟩ := entryCover under hc kr
    exact .inl (RowKept.entry_covered d he hq cq)
  | binding z =>
    rw [kr] at hr
    have eq : r = Place.binding d.f.act z := ov_mem_one.mp hr
    rw [eq] at same
    have bad : Root.binding d.f.act z = .state o := same
    cases bad
  | constant c =>
    rw [kr] at hr
    have eq : r = ⟨.constant c, []⟩ := ov_mem_one.mp hr
    rw [eq] at same
    cases same
  | state y =>
    right
    have hy := state_loc d atEvent nr hl kr
    rw [kr] at hr
    simp only [formationStore, rootSel] at hr
    split at hr
    · rename_i o' found
      have eq : r = ⟨.state o', []⟩ := ov_mem_one.mp hr
      rw [eq] at same
      have eqo : o' = o := Root.state.inj same
      subst o'
      exact ⟨y, hy, .ref ⟨.state o, []⟩, [⟨.state o, []⟩], binder_start d noBegin x hy found, rfl,
        .inl ⟨_, List.mem_singleton_self _, rfl⟩⟩
    · exact absurd hr ov_mem_none

/-- An access the row records is one of its accesses. -/
theorem access_of (d : RowRun C P Ty) {a : Access} (mem : a ∈ RowEvent.accesses d.events) :
    ∃ x : RowAccess d, x.access = a := by
  unfold RowEvent.accesses at mem
  obtain ⟨ev, hev, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨y, hy⟩ := RowInvalidation.record_access d hev
  have here : a ∈ RowEvent.accesses y.added := by
    unfold RowEvent.accesses
    exact List.mem_filterMap.mpr ⟨ev, hy, eq⟩
  rw [y.advance.one_access] at here
  exact ⟨y, (List.mem_singleton.mp here).symm⟩

/-- A root whose storage this activation reaches only through an entry
target: a binding of another activation, or the state of an object no
statement binding of the body selected when the row started. -/
def Foreign (d : RowContext C P Ty) (r : Root) : Prop :=
  RowKept.OutsideRoot d.f.act r ∨
    ∃ o, r = .state o ∧ ∀ y ∈ d.b.atomicBinders, ¬ RootPoints d.m.store d.f.act y (.state o)

/-- Each write of the row at a foreign root lies under a reached entry
target. -/
theorem foreign_covered (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) :
    RowKept.Covered d (Foreign d) d.m.store := by
  intro a ha wr out
  rcases out with out | ⟨o, root, unbound⟩
  · exact RowKept.entry d a ha wr out
  · obtain ⟨x, rfl⟩ := access_of d.toRowRun ha
    rcases state_write d noBegin x wr root with cover | ⟨y, hy, pts⟩
    · exact cover
    · exact absurd pts (unbound y hy)

end Writes

/-! ## What a surviving reference selects -/

section Targets

/-- What a reference that survives an access unbound by it holds before the
access is traced: its last record, or what it held valid when the row
started. -/
theorem traced_here (d : RowContext C P Ty) (x : RowAccess d.toRowRun) {h : Holder Ty}
    (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added) {held : Held}
    {ts : List Place} (root : x.before.root? (.binding d.f.act h.name) = some held)
    (places : held.targets = some ts) : ∀ q ∈ ts, OuterEntry.Traced d q := by
  obtain ⟨pre, s, prior, cut, mem, valid, tail, whole, later⟩ := survives
  intro q hq
  have sub : ∀ ev ∈ x.prior, ev ∈ prior := fun ev hm => by rw [whole]; simp [hm]
  rcases OuterEntry.origin_last x.path (fun a v hm => d.toRowRun.cut_claims cut a v (sub _ hm)) root places with
    ⟨init, unbound⟩ | rec
  · have none : ¬ BindsRoot (.binding d.f.act h.name) prior := by
      rintro ⟨ts', base, hm⟩
      rw [whole] at hm
      rcases List.mem_append.mp hm with early | late
      · rcases List.mem_append.mp early with a | b
        · exact unbound ⟨ts', base, a⟩
        · exact free ⟨ts', base, b⟩
      · exact later ⟨ts', base, late⟩
    exact .inr (.inr (.inr (.inr ⟨h, OuterEntry.valid_before d cut mem valid none, valid, held, init, q,
      by rw [places]; exact hq, ov_covers_refl q⟩)))
  · obtain ⟨tail', full⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
    exact OuterEntry.records_traced d h.name ts held.base (by rw [full]; simp [rec])
      (d.toRowRun.prefix_user cut.1 mem) q hq

/-- The row cannot break the fit of a traced place outside the activation
but at its entry targets: a state such a place is in is the open statement's
or one an entry target selects (`frameStateOrigins`). -/
theorem guarded (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) {q : Place}
    (traced : OuterEntry.Traced d q) (out : outsideAct d.f.act q = true) {u : Store} {ty : Ty}
    (typed : typedAt d.R.tc u (RowKept.startTy d) ty q = true) :
    RowKept.Guarded (Foreign d) (rowEntryTargets d.m.store d.b d.f.act d.j) q := by
  rcases traced with inside | const | ⟨z, hz, zc⟩ | ⟨_, begins⟩ | ⟨g, gm, gv, hg, hr, t, ht, tq⟩
  · rw [out] at inside
    cases inside
  · exact .inl const
  · exact .inr (.inl ⟨z, List.mem_append_left _ hz, zc⟩)
  · rw [noBegin] at begins
    cases begins
  cases hqr : q.root with
  | binding a n => exact .inr (.inr (.inl ⟨a, n, hqr, by simpa [outsideAct, hqr] using out⟩))
  | constant c => exact .inl ⟨c, hqr⟩
  | frozen o => simp [typedAt, hqr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
  | word o => simp [typedAt, hqr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
  | state o =>
    have tr : t.root = .state o := (ov_covers_iff.mp tq).1.symm.trans hqr
    obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
    have top : d.f ∈ d.st.frames := by rw [frames]; exact List.mem_cons_self
    obtain ⟨ts, places⟩ : ∃ ts, hg.targets = some ts := by
      cases hts : hg.targets with
      | none => simp [hts] at ht
      | some ts => exact ⟨ts, rfl⟩
    rw [places] at ht
    have origins := frameStateOrigins atomicStackHolds C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
      d.running.2.2.1 d.f top d.fn d.j d.b d.input d.point d.body d.state
    rcases origins o (.inl ⟨g, gm, gv, hg, ts, hr, places, .inl ⟨t, ht, tr⟩⟩) with
      ⟨x, label, holds⟩ | recorded
    · have stack := (atomicStackHolds C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
        d.running.2.2.1).1
      rw [frames] at stack
      obtain ⟨fn', j', b', pt, hb, cases3⟩ := HoldingChanges.stackHolding_cons stack
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pt.symm.trans d.point))
      obtain rfl := Option.some.inj (hb.symm.trans d.body)
      rcases cases3 with ⟨no, _⟩ | ⟨_, closed, _⟩ | ⟨x', o', _, label', holding, bound, _⟩
      · exact absurd label (StateRuns.label_closed no _ x)
      · have bad : some (none : Option String) = some (some x) := closed.symm.trans label
        cases bad
      · rw [holding] at holds
        have eqo : o = o' := List.mem_singleton.mp holds
        subst o'
        have opened : d.b.openState d.j d.m.store d.f.act = some ⟨.state o, []⟩ := by
          have binder : d.b.openBinder d.j = some x' := by
            unfold Body.openBinder
            cases lab : d.b.opensOnEntry[d.j]? with
            | none => rw [lab] at label'; cases label'
            | some v =>
              rw [lab] at label'
              have eqv : v = some (some x') := label'
              rw [eqv]
              rfl
          unfold Body.openState
          rw [binder, Option.bind_some]
          simp [boundState, bound]
        refine .inr (.inl ⟨⟨.state o, []⟩, List.mem_append_right _ ?_, ov_covers_iff.mpr ⟨hqr, List.nil_prefix⟩⟩)
        rw [opened]
        simp
    · exact .inr (.inr (.inr ⟨o, hqr, fun y hy pts =>
        BinderStates.binder_unnamed d.reached d.running d.point d.body hy pts (.inl recorded)⟩))

end Targets

/-! ## One selection from access to access -/

section Selection

/-- Each place of the selection that is a slot of a storage in the
activation, or lies strictly under a place of `rowEntryTargets`, is a filled
slot in the store `u`. -/
def Filled (d : RowContext C P Ty) (u : Store) (w : RowSelection Ty) : Prop :=
  ∀ q ∈ w.targets, RowOccupied.Qualifies d q → slotFilled d.R.tc u (d.R.rootTy d.st.frames u) q = true

/-- What an access keeps of the selection `w` of `h`: the selection, its fit
outside the activation but at the places of `rowEntryTargets`, and the
occupancy of its slots. An atomic begin has no event after it, so no
formation reads the fit there. -/
def Sound (d : RowContext C P Ty) (h : Holder Ty) (w : RowSelection Ty) (u : Store) (es : List RowEvent) :
    Prop :=
  RowSelected d.toRowRun h u es w ∧
  (d.node.beginsAtomic = false →
    (w.targets.all (outsideAct d.f.act) && w.held.base.all (outsideAct d.f.act)) = true →
    heldFits d.R.tc u (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name w.held = true) ∧
  Filled d u w

/-- A row that begins no statement keeps the root types it started with. -/
theorem types_here (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d.toRowRun) : d.R.rootTy d.st.frames x.before = RowKept.startTy d :=
  d.toRowRun.prefix_invariant (Q := fun u => d.R.rootTy d.st.frames u = RowKept.startTy d) rfl
    (fun y before => (RowShares.access_types d noBegin y).trans before) _
    (Nat.le_of_lt (RowFormedStep.access_index d.toRowRun x)) x.path rfl

/-- An access that a reference survives keeps the fit of what it selects
outside the activation, but at the places of `rowEntryTargets`. -/
theorem fit_kept (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) (x : RowAccess d.toRowRun)
    {h : Holder Ty} {w : RowSelection Ty} (survives : x.SurvivesTo h)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (selected : RowSelected d.toRowRun h x.before x.prior w)
    (out : (w.targets.all (outsideAct d.f.act) && w.held.base.all (outsideAct d.f.act)) = true)
    (fit : heldFits d.R.tc x.before (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name w.held = true) :
    heldFits d.R.tc x.after (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name w.held = true := by
  have typed := selected.typed
  rw [types_here d noBegin x] at typed
  refine RowKept.fit_held (h := h) (foreign_covered d noBegin) x (fun z hz => List.mem_append_left _ hz)
    selected.root typed ?_ fit
  rw [selected.places]
  intro q hq ty tq
  exact guarded d noBegin (traced_here d x survives free selected.root selected.places q hq)
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp out).1 q hq) tq

/-- An access that a reference survives keeps each slot the reference
selects filled. The storage above the slot keeps its type, since the access
replaces no proper ancestor of a selected place, and its descriptor, whose
words only an end take of that window writes. -/
theorem filled_kept (d : RowContext C P Ty) (x : RowAccess d.toRowRun) {h : Holder Ty} {w : RowSelection Ty}
    (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (selected : RowSelected d.toRowRun h x.before x.prior w) (keep : x.Keeps h w) {q : Place}
    (hq : q ∈ w.targets)
    (filled : slotFilled d.R.tc x.before (d.R.rootTy d.st.frames x.before) q = true) :
    slotFilled d.R.tc x.after (d.R.rootTy d.st.frames x.after) q = true := by
  rcases EntryOccupancy.slot_cases (tc := d.R.tc) q with any | ⟨p, j, rfl⟩
  · exact any _ _
  rcases RowKept.edit_of_advance x.advance with eq | ⟨wr, edit, nc⟩
  · rw [← eq]
    exact filled
  have nr : x.access.kind ≠ .read := by
    intro read
    simp [Access.writes, read] at wr
  have tests := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).1
  have notP : x.access.place.covers p ≠ true :=
    RowKept.protected_targets tests wr hq p (ov_covers_below p _) (by simp [Place.below])
  have roots : d.R.rootTy d.st.frames x.after p.root = d.R.rootTy d.st.frames x.before p.root := by
    cases begins : d.node.beginsAtomic with
    | false => rw [RowShares.access_types d begins x]
    | true =>
      obtain ⟨e, he, isBegin⟩ := List.any_eq_true.mp begins
      obtain ⟨n, b, g, rfl⟩ : ∃ n b g, e = .atomicBegin n b g := by
        cases e with
        | atomicBegin n b g => exact ⟨n, b, g, rfl⟩
        | _ => simp at isBegin
      exact RowShares.rootTy_off_state d.R d.st.frames x.before x.after
        (RowInvalidation.begin_not_state (d.toRowRun.atomic_only he) survives free nr selected.root
          selected.places (p.below [Layout.slots, j]) (.inl hq))
  have stored : RowEdit.storageAt d.R.tc x.after (d.R.rootTy d.st.frames x.after) p =
      RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) p := by
    rw [EntryOccupancy.storageAt_root roots]
    rcases edit with same | ⟨v, put⟩
    · rw [← same]
    · exact RowEdit.storageAt_put put (fun c => absurd c notP)
  refine (EntryOccupancy.slotFilled_same stored fun T hT => ?_).trans filled
  have word : ∀ i, i ≠ Layout.slots → wordAt x.after p i = wordAt x.before p i := by
    intro i ne
    refine (EntryOccupancy.word_head (edit.head ?_)).symm
    intro cover
    rcases EntryOccupancy.cover_one cover with above | place
    · exact notP above
    obtain ⟨pre, op, dest, post, s, prior, events, boundary, ⟨k, window⟩, sa, atEvent, kind, written⟩ :=
      EntryOccupancy.word_write d x nr hT ne place
    have carried := RowShares.carried_of_unwritten atEvent (by simp [refWrites, Ev.boundRefs]) survives
    obtain ⟨G, entry⟩ := d.shares
    have shared := RowShares.shared_of_witnesses
      (RowShares.rowBoundaryWitnesses C P Ty d G entry pre s prior boundary)
    obtain ⟨y, places, _, apart⟩ := RowPop.window_noProper_selected k events boundary shared carried.1
      carried.2.2.1 carried.2.1 atEvent kind written selected
    have no := apart.1 k.window (by simp [Sel.places]) _ (by rw [places]; exact hq)
    have yes : machineRel.properPrefix p (p.below [Layout.slots, j]) = true := by
      simp [machineRel, Place.below, List.isPrefixOf_iff_prefix]
    rw [window, yes] at no
    cases no
  simp only [descriptor, word _ RowEditClass.len_ne_slots, word _ RowEditClass.head_ne_slots,
    word _ RowEditClass.cap_ne_slots]

/-- An access that a reference survives and that does not bind it keeps its
selection sound. -/
theorem step_sound (kept : RowSelectionKept) (d : RowContext C P Ty) (x : RowAccess d.toRowRun)
    {h : Holder Ty} {w : RowSelection Ty} (survives : x.SurvivesTo h)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added) (before : Sound d h w x.before x.prior) :
    Sound d h w x.after (x.prior ++ x.added) := by
  obtain ⟨selected, fit, filled⟩ := before
  have keep := RowInvalidation.rowInvalidationSound C P Ty d x h w x.matched survives free selected
  exact ⟨kept C P Ty d x h w x.matched survives free selected keep,
    fun noBegin out => fit_kept d noBegin x survives free selected out (fit noBegin out),
    fun q hq qual => filled_kept d x survives free selected keep hq (filled q hq qual)⟩

/-- Each slot a reference valid when the row starts selects is filled then,
where the open statement's state has its shape: the slot holds a value, and
the binding, the entry target or the state above it fits its type. -/
theorem start_filled (openShape : OpenStateShapedOnEntry) (d : RowContext C P Ty) {h : Holder Ty}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) {w : RowSelection Ty}
    (selected : RowSelected d.toRowRun h d.m.store [] w) : Filled d d.m.store w := by
  intro q hq qual
  rcases EntryOccupancy.slot_cases (tc := d.R.tc) q with any | ⟨p, j, rfl⟩
  · exact any _ _
  obtain ⟨U, typed, fit⟩ := OuterEntry.held_fit_typed d mem valid selected.root
    (t := p.below [Layout.slots, j]) (by rw [selected.places]; exact hq)
  have occ := EntriesTyped.occupied fit
  by_cases const : ∃ c, (p.below [Layout.slots, j]).root = .constant c
  · obtain ⟨c, hc⟩ := const
    exact EntryOccupancy.filled_constant d hc occ
  obtain ⟨u, hu, _⟩ := RowKept.typed_walk typed (fun c hc => const ⟨c, hc⟩)
  have whole : ∀ T, RowKept.startTy d p.root = some T →
      holdsFitExcept d.R.tc d.m.store T ⟨p.root, []⟩ [] = true →
      slotFilled d.R.tc d.m.store (RowKept.startTy d) (p.below [Layout.slots, j]) = true := by
    intro T hT fitT
    refine EntryOccupancy.filled_under d (z := ⟨p.root, []⟩) (U := T) occ hT (by simp [RowKept.walk]) fitT
      (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩) ?_
    intro eq
    have path := congrArg Place.path eq
    simp [Place.below] at path
  rcases qual with inside | ⟨t, ht, cover, ne⟩
  · obtain ⟨n, root⟩ : ∃ n, p.root = .binding d.f.act n := by
      have at' : outsideAct d.f.act ⟨p.root, []⟩ = false := inside
      unfold outsideAct at at'
      cases hr : p.root with
      | binding a n =>
        simp only [hr, bne_eq_false_iff_eq] at at'
        exact ⟨n, by rw [at']⟩
      | _ => simp [hr] at at'
    have hT : RowKept.startTy d (.binding d.f.act n) = some u := by
      rw [← root]
      exact hu
    have declared := own_of_typed d hT
    have here : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    have good := RowEdit.prefix_good (d := d.toRowRun) (List.nil_prefix (l := d.node.evs))
    have resolved := (good.holders.paths h (by rw [here]; exact mem) w.loc selected.member).known
    have outs := (EntriesTyped.inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at outs
    have lroot := local_root outs.1 resolved selected.selection hq root
    have live := validRootsLiveAfterPrefix C P Ty d.R d.fn d.j d.b d.node d.input [] d.node.evs d.reached.1.1
      d.reached.1.2.1 d.body d.atNode d.state rfl h mem valid w.loc selected.member n lroot
      (by simp [Body.isOwn, declared])
    have agree := d.agrees
    simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agree
    have bound := List.all_eq_true.mp agree.1.1.1.1.1 n live
    have fitT : holdsFitExcept d.R.tc d.m.store u (Place.binding d.f.act n) [] = true := by
      simpa only [declared] using bound
    exact whole u hu (by rw [root]; exact fitT)
  · rcases List.mem_append.mp ht with hole | opened
    · obtain ⟨V, tv, fv⟩ := EntryOccupancy.entry_fit d hole
      obtain ⟨u', hu', walk⟩ := RowKept.typed_walk tv
        (fun c hc => const ⟨c, (ov_covers_iff.mp cover).1.trans hc⟩)
      exact EntryOccupancy.filled_under d occ hu' walk fv cover ne
    · have found : d.b.openState d.j d.m.store d.f.act = some t := by simpa using opened
      obtain ⟨x, hb, hs⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨o, rfl, _⟩ := OpenStateRootTyped.boundState_eq hs
      have proot : p.root = .state o := (ov_covers_iff.mp cover).1
      have label := OpenStateRootTyped.label_of_open hb
      have binder := BinderSet.label_binder d.j (List.getElem?_eq_some_iff.mp d.atNode).1 x label
      obtain ⟨T, declared⟩ := RowEditEvents.atomic_ref d.toRowRun binder
      have shape := openShape C P Ty d x T _ hb declared found
      have last := openStateRootTyped C P Ty d x T _ hb declared hs
      have first : RowKept.startTy d (.state o) = some T :=
        (congrFun (RowShares.boundary_types d (OpenStateRootTyped.open_no_begin d label) d.finalBoundary)
          (.state o)).symm.trans last
      exact whole T (by rw [proot]; exact first) (by rw [proot]; exact shape)

/-- A reference valid when the row starts has a sound selection then. -/
theorem start_sound (openShape : OpenStateShapedOnEntry) (d : RowContext C P Ty) {h : Holder Ty}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) : ∃ w, Sound d h w d.m.store [] := by
  obtain ⟨w, selected, fit⟩ := selected_on_entry d h mem valid
  exact ⟨w, selected, fun _ _ => RowFormedStep.heldFits_mono (by simp) fit,
    start_filled openShape d mem valid selected⟩

/-- After its last binding a reference has a sound selection, where the
boundary before the binding's event is shaped and selected and the boundaries
up to it are occupied. -/
theorem bound_sound (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (shaped : BoundaryShaped d pre s) (selected : BoundarySelected d pre s prior) (x : RowAccess d.toRowRun)
    (lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length)
    (hi : (RowEvent.accesses x.prior).length < (d.captures (pre ++ [e])).accesses)
    (occupied : ∀ pre s prior, d.boundary pre s prior →
      (RowEvent.accesses prior).length ≤ (RowEvent.accesses x.prior).length →
      RowOccupied.BoundaryOccupied d pre s ∧ RowOccupied.EntryInnerFilled d s)
    {h : Holder Ty} (survives : x.SurvivesTo h) (binds : BindsRoot (.binding d.f.act h.name) x.added) :
    ∃ w, Sound d h w x.after (x.prior ++ x.added) := by
  have present := RowFormedStep.rowFormedStep C P Ty d pre e post s prior split cut shaped selected x lo hi
  obtain ⟨w, chosen⟩ :=
    RowLastBinding.rowLastBinding_at rowSharingInduction d x h present x.matched survives binds
  refine ⟨w, chosen, fun noBegin out => ?_, fun q hq qual =>
    RowOccupied.occupied_of_boundary d x binds chosen occupied q hq qual⟩
  obtain ⟨ts, base, record⟩ := binds
  have user : machineName h.name = false := by
    obtain ⟨_, _, _, later, hm, _⟩ := survives
    exact d.toRowRun.prefix_user later.1 hm
  rcases (rowPrefixBindings C P Ty d).1.2 x _ ts base record with
    transfer | atomic | ⟨pre', e', post', i, name, split', slot, hroot, source⟩
  · simp [d.source_not_transfer user ts base] at transfer
  · obtain ⟨z, q, g, last, _⟩ := atomicBindMatches_root atomic
    have begins : d.node.beginsAtomic = true := List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    rw [noBegin] at begins
    cases begins
  · have nameEq : name = h.name := ((Root.binding.inj hroot).2).symm
    subst nameEq
    have mem : h.name ∈ d.node.evs.flatMap Ev.boundRefs :=
      List.mem_flatMap.mpr ⟨e', by simp [split'], List.mem_of_getElem? slot⟩
    unfold RowAccess.sourceAt at source
    obtain ⟨_, _, _, _, sel, _, _, _, pick⟩ := source
    obtain ⟨ht, hb, places⟩ := RowLastBinding.heldOf_record pick
    have write := RowBinding.recorded_write x.advance record pick
    have stored : x.after.root? (.binding d.f.act h.name) = some (RowBinding.heldOf sel) := by
      rw [write, Store.root?_setRoot_self]
    have heldEq : w.held = RowBinding.heldOf sel := Option.some.inj (chosen.root.symm.trans stored)
    have targets : w.targets = sel.places := by
      have t := chosen.places
      rw [heldEq, RowBinding.heldOf_targets] at t
      exact (Option.some.inj t).symm
    have outs : ts.all (outsideAct d.f.act) = true := by
      rw [← places, ← targets]
      exact (Bool.and_eq_true_iff.mp out).1
    have fit := (RowFormedStep.formed_present d split cut shaped selected x lo hi mem record ht hb).2.2 outs
    have same : ∀ q ∈ sel.places, x.after.get? q = x.before.get? q := by
      intro q hq
      have o := List.all_eq_true.mp outs q (by rw [← places]; exact hq)
      rw [write]
      refine RowLastBinding.get?_setRoot_other _ _ _ (fun root => ?_)
      simp [outsideAct, root] at o
    rw [heldEq, RowLastBinding.heldFits_congr same]
    exact fit

end Selection

/-! ## The boundaries in order -/

section Boundaries

/-- A fact of the cuts from one cut on, which each access after it keeps,
holds at each later cut. -/
theorem segment (d : RowRun C P Ty) {Q : Store → List RowEvent → Prop} {row0 : Row P} {s0 : Store}
    {prior0 : List RowEvent}
    (path0 : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row0 s0 prior0)
    (start : Q s0 prior0) {row : Row P} {s : Store} {prior : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s prior)
    (step : ∀ x : RowAccess d, (RowEvent.accesses prior0).length ≤ (RowEvent.accesses x.prior).length →
      (RowEvent.accesses x.prior).length < (RowEvent.accesses prior).length → Q x.before x.prior →
      Q x.after (x.prior ++ x.added))
    (lo : (RowEvent.accesses prior0).length ≤ (RowEvent.accesses prior).length)
    (hi : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length) : Q s prior := by
  suffices all : ∀ n, (RowEvent.accesses prior0).length ≤ n → n ≤ (RowEvent.accesses prior).length →
      ∀ (row' : Row P) (u : Store) (es : List RowEvent),
        RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row' u es →
        (RowEvent.accesses es).length = n → Q u es from all _ lo (Nat.le_refl _) row s prior path rfl
  intro n
  induction n with
  | zero =>
    intro low _ row' u es cut count
    obtain ⟨eqs, eqe⟩ := cut.same_cut d.f.point path0 (by omega)
    rw [eqs, eqe]
    exact start
  | succ n ih =>
    intro low high row' u es cut count
    by_cases first : (RowEvent.accesses prior0).length = n + 1
    · obtain ⟨eqs, eqe⟩ := cut.same_cut d.f.point path0 (by omega)
      rw [eqs, eqe]
      exact start
    · obtain ⟨x, hx⟩ := d.access_at n (by omega)
      obtain ⟨eqs, eqe⟩ := cut.same_cut d.f.point (RowPrefix.step x.path x.advance)
        (by rw [RowShares.added_count x]; omega)
      rw [eqs, eqe]
      exact step x (by omega) (by omega) (ih (by omega) (by omega) x.row x.before x.prior x.path hx)

/-- The first boundary is the row's start. -/
theorem start_cut (d : RowContext C P Ty) {s : Store} {prior : List RowEvent} (cut : d.boundary [] s prior) :
    s = d.m.store ∧ prior = [] := by
  obtain ⟨_, count, row, path, _⟩ := cut
  exact path.same_cut d.f.point
    (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act) (initial := d.m.store))
    (by rw [count]; rfl)

/-- A reference valid after an event that records no binding of it was valid
before the event. -/
theorem holder_before (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s s' : Store}
    {prior prior' tail : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (cut' : d.boundary (pre ++ [e]) s' prior') {h : Holder Ty}
    (mem : h ∈ (d.captures (pre ++ [e])).input.holders) (valid : h.invalid = none)
    (whole : prior' = prior ++ tail) (free : ¬ BindsRoot (.binding d.f.act h.name) tail) :
    h ∈ (d.captures pre).input.holders := by
  by_cases begins : ∃ n q g, e = .atomicBegin n q g
  · obtain ⟨n, q, g, rfl⟩ := begins
    obtain ⟨rfl, _, _⟩ := RowShares.begin_alone (d := d.toRowRun) split
    obtain ⟨_, rfl⟩ := start_cut d cut
    have here : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    rw [here]
    exact OuterEntry.valid_before d cut' mem valid (by rw [whole]; simpa using free)
  have fold := RowShares.input_append d.toRowRun pre [e]
  rw [fold] at mem
  refine EntryHolder.earlier_of_unbound (h := h) (input := (d.captures pre).input) d.context [e] ?_ valid mem
  intro hit
  have bound : h.name ∈ e.boundRefs := by
    have hit' : h.name ∈ refWrites e := by simpa using hit
    unfold refWrites at hit'
    rcases List.mem_append.mp hit' with bound | atomic
    · exact bound
    · cases e with
      | atomicBegin n q g => exact absurd ⟨n, q, g, rfl⟩ begins
      | _ => simp at atomic
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp bound
  have within := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨y, ts, base, source⟩ := d.toRowRun.source_records.1 pre e post split i h.name hi
  obtain ⟨lower, index, record⟩ := RowAccess.sourceAt_parts source
  have c0 : (d.captures pre).accesses = (RowEvent.accesses prior).length :=
    (d.toRowRun.position_of_boundary _ _ _ cut).2.1
  have c1 : (d.captures (pre ++ [e])).accesses = (RowEvent.accesses prior').length :=
    (d.toRowRun.position_of_boundary _ _ _ cut').2.1
  obtain ⟨_, _, _, path, _⟩ := cut
  obtain ⟨_, _, _, path', _⟩ := cut'
  obtain ⟨t1, h1⟩ := RowPrefix.prefix_of_le d.f.point path y.path (by omega)
  obtain ⟨t2, h2⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step y.path y.advance) path'
    (by rw [RowShares.added_count y]; omega)
  have parts : prior ++ tail = prior ++ (t1 ++ (y.added ++ t2)) := by
    rw [← whole, ← h2, ← h1]
    simp only [List.append_assoc]
  have eq : tail = t1 ++ (y.added ++ t2) := List.append_cancel_left parts
  exact free ⟨ts, base, by rw [eq]; simp [record]⟩

/-- What the row has at each event boundary: its shape, and a sound selection
of each reference valid there. -/
structure BoundarySound (d : RowContext C P Ty) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent) :
    Prop where
  shaped : BoundaryShaped d pre s
  selected : ∀ h ∈ (d.captures pre).input.holders, h.invalid = none → ∃ w, Sound d h w s prior

variable {d : RowContext C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}

theorem BoundarySound.occupied (B : BoundarySound d pre s prior) : RowOccupied.BoundaryOccupied d pre s := by
  intro g gm valid
  obtain ⟨w, chosen, _, filled⟩ := B.selected g gm valid
  exact ⟨w.held, w.targets, chosen.root, chosen.places, filled⟩

theorem BoundarySound.fits (B : BoundarySound d pre s prior) (split : d.node.evs = pre ++ e :: post)
    (cut : d.boundary pre s prior) : BoundarySelected d pre s prior := by
  intro g gm valid
  cases begins : d.node.beginsAtomic with
  | false =>
    obtain ⟨w, chosen, fit, _⟩ := B.selected g gm valid
    refine ⟨w, chosen, fun out => ?_⟩
    rw [RowFormedStep.holes_eq d split begins]
    exact fit begins out
  | true =>
    obtain ⟨ev, hev, isBegin⟩ := List.any_eq_true.mp begins
    obtain ⟨n, q, gd, rfl⟩ : ∃ n q gd, ev = .atomicBegin n q gd := by
      cases ev with
      | atomicBegin n q gd => exact ⟨n, q, gd, rfl⟩
      | _ => simp at isBegin
    have len := congrArg List.length (split.symm.trans (d.toRowRun.atomic_only hev))
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    obtain rfl : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨rfl, rfl⟩ := start_cut d cut
    have here : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    rw [here] at gm
    obtain ⟨w, chosen, fit⟩ := selected_on_entry d g gm valid
    exact ⟨w, chosen, fun _ => RowFormedStep.heldFits_mono (by simp) fit⟩

/-- Every event boundary of the row is sound, by induction over the node's
events. -/
theorem boundary_sound (kept : RowSelectionKept) (openShape : OpenStateShapedOnEntry) (d : RowContext C P Ty) :
    ∀ n (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), pre.length = n → d.boundary pre s prior →
      BoundarySound d pre s prior := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro pre s prior len cut
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, e, rfl⟩
  · refine ⟨RowShape.rowShapeStart_of_openState openShape C P Ty d s prior cut, fun h mem valid => ?_⟩
    obtain ⟨rfl, rfl⟩ := start_cut d cut
    have here : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    rw [here] at mem
    exact start_sound openShape d mem valid
  rw [List.concat_eq_append] at len cut ⊢
  obtain ⟨⟨post, whole⟩, _⟩ := id cut
  have split : d.node.evs = pre0 ++ e :: post := by rw [← whole]; simp
  obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists pre0 ⟨e :: post, split.symm⟩
  have B0 := ih pre0.length (by rw [← len]; simp) pre0 s0 prior0 rfl cut0
  have c0 : (d.captures pre0).accesses = (RowEvent.accesses prior0).length :=
    (d.toRowRun.position_of_boundary _ _ _ cut0).2.1
  have c1 : (d.captures (pre0 ++ [e])).accesses = (RowEvent.accesses prior).length :=
    (d.toRowRun.position_of_boundary _ _ _ cut).2.1
  have mono := RowShares.accesses_le d.toRowRun pre0 [e]
  have fits0 := B0.fits split cut0
  have occupied : ∀ pre' s' prior', d.boundary pre' s' prior' →
      (RowEvent.accesses prior').length < (RowEvent.accesses prior).length →
      RowOccupied.BoundaryOccupied d pre' s' ∧ RowOccupied.EntryInnerFilled d s' := by
    intro pre' s' prior' cut' lt
    have shorter : pre'.length < n := by
      apply Nat.lt_of_not_le
      intro le
      obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le cut.1 cut'.1 (by rw [len]; exact le)
      have more := RowShares.accesses_le d.toRowRun (pre0 ++ [e]) t
      rw [ht] at more
      have c2 : (d.captures pre').accesses = (RowEvent.accesses prior').length :=
        (d.toRowRun.position_of_boundary _ _ _ cut').2.1
      omega
    exact ⟨(ih _ shorter pre' s' prior' rfl cut').occupied, entryInnerFilled d cut'⟩
  refine ⟨RowShape.rowShapeStep C P Ty d pre0 e post s0 s prior0 prior split cut0 cut B0.shaped fits0
    B0.occupied, fun h mem valid => ?_⟩
  have total : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length := by
    have more := RowShares.accesses_le d.toRowRun (pre0 ++ [e]) post
    rw [whole, (d.capturePositions d.node.evs).2.1, ← d.toRowRun.access_count] at more
    omega
  obtain ⟨_, _, _, path0, _⟩ := id cut0
  obtain ⟨_, _, _, path, _⟩ := id cut
  have carried := segment d.toRowRun
    (Q := fun u es => ∀ tail, prior = es ++ tail → ¬ BindsRoot (.binding d.f.act h.name) tail →
      ∃ w, Sound d h w u es) path0
    (fun tail at0 free => B0.selected h (holder_before d split cut0 cut mem valid at0 free) valid) path
    (fun x lo hi before tail at' free => by
      have survives : x.SurvivesTo h := ⟨_, s, prior, cut, mem, valid, tail, at', free⟩
      by_cases binds : BindsRoot (.binding d.f.act h.name) x.added
      · exact bound_sound d split cut0 B0.shaped fits0 x (by omega) (by omega)
          (fun pre' s' prior' cut' le => occupied pre' s' prior' cut' (by omega)) survives binds
      · obtain ⟨w, sound⟩ := before (x.added ++ tail) (at'.trans (List.append_assoc _ _ _)) (by
          rintro ⟨ts, base, record⟩
          rcases List.mem_append.mp record with here | later
          · exact binds ⟨ts, base, here⟩
          · exact free ⟨ts, base, later⟩)
        exact ⟨w, step_sound kept d x survives binds sound⟩)
    (by omega) total
  exact carried [] (List.append_nil _).symm (by simp [BindsRoot])

/-- Each place of `rowEntryTargets` strictly inside a place a valid reference
selects outside the activation is a filled slot at the boundary: it was one
when the row started, under what the selection is traced to
(`OuterEntry.target_traced`), and the row keeps it. -/
theorem inner_entry (d : RowContext C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {h : Holder Ty} (mem : h ∈ (d.captures pre).input.holders)
    (valid : h.invalid = none) {w : RowSelection Ty} (selected : RowSelected d.toRowRun h s prior w) :
    ∀ q ∈ w.targets, outsideAct d.f.act q = true → ∀ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j,
      q.covers t = true → t ≠ q → slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = true := by
  intro q hq out t ht cover ne
  rcases List.mem_append.mp ht with hole | opened
  · rcases EntryOccupancy.slot_cases (tc := d.R.tc) t with any | ⟨p, j, rfl⟩
    · exact any _ _
    rw [EntryOccupancy.occupancy_kept d cut hole]
    have troot := (ov_covers_iff.mp cover).1
    rcases OuterEntry.target_traced d cut mem valid selected.root selected.places q hq with
      inside | ⟨c, hc⟩ | ⟨z, hz, zc⟩ | ⟨⟨o, ho⟩, begins⟩ | source
    · rw [out] at inside
      cases inside
    · exact EntryOccupancy.filled_constant d (troot.trans hc) (EntryOccupancy.entry_present d hole)
    · refine EntryOccupancy.inner_filled d hole hz (ov_covers_trans zc cover) ?_
      rintro rfl
      exact ne (covers_antisymm zc cover)
    · have no := (d.toRowRun.entry_state hole (troot.trans ho)).2.1
      rw [begins] at no
      cases no
    · by_cases const : ∃ c, q.root = .constant c
      · obtain ⟨c, hc⟩ := const
        exact EntryOccupancy.filled_constant d (troot.trans hc) (EntryOccupancy.entry_present d hole)
      · exact OuterEntry.counted d hole source cover (fun eq => ne eq.symm) (fun c hc => const ⟨c, hc⟩)
  · have found : d.b.openState d.j d.m.store d.f.act = some t := by simpa using opened
    obtain ⟨x, _, bound⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨o, rfl, _⟩ := OpenStateRootTyped.boundState_eq bound
    rfl

end Boundaries

end RowBoundary

open RowBoundary

/-- At each event boundary each valid reference has a selection, whose slots
the descriptors count as filled. -/
theorem rowBoundarySelected_of (kept : RowSelectionKept) (openShape : OpenStateShapedOnEntry) :
    RowBoundarySelected := by
  intro C P Ty _ _ d pre s prior cut
  refine ⟨fun t ht out filled => entryOccupancyKept C P Ty d pre s prior cut t ht out filled,
    fun h mem valid => ?_⟩
  obtain ⟨w, selected, _, filled⟩ := (boundary_sound kept openShape d _ pre s prior rfl cut).selected h mem valid
  exact ⟨w, selected, filled, inner_entry d cut mem valid selected⟩

/-- The last boundary is the row's end, where the binding alone decides what
a selection holds. -/
theorem rowSelectedOccupied_of (kept : RowSelectionKept) (openShape : OpenStateShapedOnEntry) :
    RowSelectedOccupied := by
  intro C P Ty _ _ d h w mem valid selected _ entries q hq qualifies _ _
  have final : h ∈ (d.captures d.node.evs).input.holders := by
    rw [(d.toRowRun.capturePositions d.node.evs).2.2.1, ← d.output_after]
    exact mem
  obtain ⟨w', selected', _, filled⟩ :=
    (boundary_sound kept openShape d _ _ _ _ rfl d.finalBoundary).selected h final valid
  have held : w.held = w'.held := Option.some.inj (selected.root.symm.trans selected'.root)
  have targets : w.targets = w'.targets := by
    have places := selected.places
    rw [held, selected'.places] at places
    exact (Option.some.inj places).symm
  exact .inr (filled q (by rw [← targets]; exact hq) qualifies)

/-- What a last binding selects is counted filled. -/
theorem rowBindingOccupied_of (kept : RowSelectionKept) (openShape : OpenStateShapedOnEntry) :
    RowBindingOccupied :=
  RowOccupied.rowBindingOccupied_of_boundaries fun _ _ _ _ _ d pre s prior cut =>
    ⟨(boundary_sound kept openShape d _ pre s prior rfl cut).occupied, entryInnerFilled d cut⟩

/-- The places a formation selects exist, and fit outside the activation. -/
theorem rowFormedPlacesPresent_of (kept : RowSelectionKept) (openShape : OpenStateShapedOnEntry) :
    RowFormedPlacesPresent := by
  intro C P Ty _ _ d x
  obtain ⟨pre, e, sa, post, left, right, events, inside, count⟩ := x.positions.1
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, events.symm⟩
  have B := boundary_sound kept openShape d _ pre s prior rfl cut
  have next := RowShares.accesses_event d.toRowRun pre e
  have len := congrArg List.length inside
  simp only [List.length_append, List.length_cons] at len
  exact RowFormedStep.rowFormedStep C P Ty d pre e post s prior events cut B.shaped (B.fits events cut) x
    (by omega) (by omega)

/-- The last binding of a surviving reference gives its selection. -/
theorem rowLastBinding_of' (kept : RowSelectionKept) (openShape : OpenStateShapedOnEntry) : RowLastBinding :=
  RowLastBinding.rowLastBinding_of rowSharingInduction (rowFormedPlacesPresent_of kept openShape)

end Kernel
