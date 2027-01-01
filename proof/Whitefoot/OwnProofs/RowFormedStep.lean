module

public import Whitefoot.OwnProofs.Anchors
public import Whitefoot.OwnProofs.FormedFit
public import Whitefoot.OwnProofs.RowFormed
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.EntryOccupancy
public import Whitefoot.OwnProofs.RowOuterEntry
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OwnProofs.StateLanding
public import Whitefoot.OwnProofs.OpenStateRootTyped
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-!
# The places a formation selects exist and fit (part L4, block D, part 4c, #1638)

`rowFormedStep` proves `RowFormedStep`. A formation selects its
places by the steps of its written place, from where the place starts: an
own-mode binding, a constant, a parameter's entry target or the selection of a
valid reference (`start`). At the boundary before its event each start exists.
`FormedFit.steps` applies `Grounded.step` to carry existence and fit along the
path. The length of selected entries has its own place (`lengthPlace_iff`).

* a binding of the activation is live, since a formation reads only a live
  owner and a valid reference's own-mode roots are live, and `BoundaryShaped`
  gives a live binding's fit;
* outside the activation, a start fits but at the reached entry targets and
  the open statement's state (`BoundarySelected`, or as such a target itself),
  and at or under one of these the step reads the target's own fit
  (`restart_outside`). A descriptor word exists only in a storage that is
  there, so a slot the formation starts at must be filled
  (`RowOccupied.BoundaryOccupied`). `openStateRootTyped` gives the type the stack has for
  the open state's object at the row's end, and a row that forms a reference
  keeps that type from each of its boundaries to its end.

The event's own accesses before the record write no root that has a type, so
what holds at the boundary holds in the store before the record
(`formed_present`). The key sets the record names are those of the reference
or the entry target the formation, and the selecting set of an entries
formation, start through, and that set itself [PRE-1]: the first are held at
the boundary (`KeySetsHeld`), and the formation reads the last there
(`captured_held`). Outside the activation the places fit but at the reached
entry targets and the open state, without the pending destination that
`FormedPlacesPresentAt` also exempts.
-/

@[expose] public section


namespace Kernel
namespace RowFormedStep

open RowHeldFit FormedFit

/-! ## Selections -/

section Selections

variable {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty}

/-- The type of each place a selection of a reference to `t` holds. -/
def placeTy (tc : TypeCells Ty) (t : Ty) : Sel → Option Ty
  | .one _ => some t
  | .elems .. => tc.rangeElem? t

theorem selFits_iff {K : List Place} {t : Ty} {sel : Sel} :
    selFitsExcept tc s K t (some sel) = true ↔
      ∃ v, placeTy tc t sel = some v ∧ ∀ q ∈ sel.places, holdsFitExcept tc s v q K = true := by
  cases sel with
  | one q => simp [selFitsExcept, placeTy, Sel.places]
  | elems b es =>
    cases h : tc.rangeElem? t with
    | none => simp [selFitsExcept, placeTy, h]
    | some e => simp [selFitsExcept, placeTy, Sel.places, h]

theorem heldFits_mono {lent : ObjId → Bool} {K L : List Place} (sub : ∀ z ∈ K, z ∈ L) {b : Body Ty} {x : String}
    {held : Held}
    (h : heldFits lent tc s K b x held = true) : heldFits lent tc s L b x held = true := by
  unfold heldFits at h ⊢
  cases hd : b.decl? x with
  | none => simp [hd] at h
  | some tm =>
    obtain ⟨t, m⟩ := tm
    cases m with
    | own => simp [hd] at h
    | ref =>
      simp only [hd, Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      cases hs : held.sel? with
      | none => simp [hs, selFitsExcept] at h
      | some sel =>
        rw [hs] at h
        obtain ⟨v, hv, each⟩ := selFits_iff.mp h.1
        exact selFits_iff.mpr ⟨v, hv, fun q hq => holdsFit_mono sub (each q hq)⟩

theorem held_parts {held : Held} {sel : Sel} (h : held.sel? = some sel) :
    held.targets = some sel.places ∧ held.base = sel.base? := by
  cases held <;> simp [Held.sel?] at h
  all_goals subst h; exact ⟨rfl, rfl⟩

/-- A place that holds a value exists. -/
theorem value_exists (roots : RootsExist s) {q : Place} {v : Owned} (hg : s.get? q = some (.owned v)) :
    s.placeExists q = true :=
  (rel_placeExists_of_get (fun r hr => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hr
    exact roots r w (ov_root?_mem hw)) hg).1

/-- Stores with the same activations that agree under a place's root agree on
its existence. -/
theorem exists_same {q : Place} (acts : u.acts = s.acts)
    (same : ∀ p, u.get? ⟨q.root, p⟩ = s.get? ⟨q.root, p⟩) : u.placeExists q = s.placeExists q := by
  have r : u.rootExists q.root = s.rootExists q.root := by
    cases q.root <;> simp only [Store.rootExists, acts]
  unfold Store.placeExists Store.holds
  simp only [r, same]

/-- Follow the particular head chosen by the lookup. Each nested step
has a handle in the old store, so preservation only needs to cover frozen
values named by handles. -/
private theorem replay_lookup {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {hs : List Place} {o : ObjId} {T : Ty}
    (found : RowEdit.reachTy tc s rt hs (.frozen o) = some T) :
    ∃ q ∈ hs, (∃ ys, Leads s q ys o) ∧ ∃ k t, RowEdit.handleHead tc s rt q = some (k, t) ∧
      ∀ u rt', Anchors.Along q s u → RowEdit.handleHead tc u rt' q = some (k, t) →
        RowEdit.FrozenOccurrence tc u rt' o T := by
  refine RowEdit.reachTy_induction (fun x a =>
    ∃ q ∈ hs, (∃ ys, Leads s q ys x) ∧ ∃ k t, RowEdit.handleHead tc s rt q = some (k, t) ∧
      ∀ u rt', Anchors.Along q s u → RowEdit.handleHead tc u rt' q = some (k, t) →
        RowEdit.FrozenOccurrence tc u rt' x a) ?_ ?_ found
  · intro q mem x t a read address kind
    exact ⟨q, mem, ⟨[], .last (Anchors.handle_in read)⟩, x, a,
      by simp [RowEdit.handleHead, read, address, kind], fun _ _ _ head => .head head⟩
  · rintro x a ⟨q, mem, ⟨xs, prior⟩, k, t, head, replay⟩ v root l y e b read path kind
    have top : s.get? ⟨.frozen x, []⟩ = some (.owned v) := root
    have child := ov_get_path top l
    rw [read, Option.map_some] at child
    have parent : EnteredFrom s q ((Place.mk (.frozen x) []).below l) :=
      ⟨xs, x, rfl, prior⟩
    have below : EnteredFrom s q ⟨.frozen y, []⟩ :=
      parent.trans ⟨[], y, rfl, .last (Anchors.handle_in child)⟩
    obtain ⟨ys, j, eq, chain⟩ := below
    obtain rfl := Root.frozen.inj eq
    exact ⟨q, mem, ⟨ys, chain⟩, k, t, head, fun u rt' kept current =>
      .nested (replay u rt' kept current) (kept x v root ⟨xs, prior⟩) read path kind⟩

variable [DecidableEq Ty]

/-- The storage root is common to a word and its parent, or a range and
its slots. Replay the route under that same root even when no slot exists. -/
theorem replay_position {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {hs : List Place} {o : ObjId} {T : Ty} {z : Sel}
    (fit : FrozenFits tc rt s) (placed : RowEdit.selectionPlaced tc s (RowEdit.reachTy tc s rt hs) T z = true)
    (root : z.storage.root = .frozen o) :
    ∃ q ∈ hs, ∃ k t, RowEdit.handleHead tc s rt q = some (k, t) ∧
      ∀ u rt', Anchors.Along q s u → RowEdit.handleHead tc u rt' q = some (k, t) →
        EntriesTyped.SupportedPosition tc u rt' T z := by
  have typed : ∃ a, RowEdit.reachTy tc s rt hs z.storage.root = some a := by
    cases z with
    | one p => exact (RowEdit.placed_of_selection placed).rooted
    | elems base es =>
      have test : RowEdit.selectionTyped tc s (RowEdit.reachTy tc s rt hs) T (.elems base es) = true := by
        simpa only [RowEdit.selectionPlaced, Bool.or_false] using placed
      obtain ⟨_, _, storage, _⟩ := RowEdit.range_types test
      exact RowHeldFit.root_typed (RowEdit.storage_facts storage).1
  rw [root] at typed
  obtain ⟨a, found⟩ := typed
  obtain ⟨q, mem, held, k, t, head, replay⟩ := replay_lookup found
  obtain ⟨v, value, _⟩ := fit.of_reachTy hs o a found
  refine ⟨q, mem, k, t, head, ?_⟩
  intro u rt' kept current
  have same := (kept o v value held).trans value.symm
  refine EntriesTyped.SupportedPosition.of_addresses ?_ placed
  intro p eq b address
  have atRoot := eq.trans root
  simp only [RowEdit.addressTy, atRoot, found, Option.bind_some] at address
  refine ⟨a, .inr ⟨o, atRoot, replay u rt' kept current⟩, ?_⟩
  rw [atRoot]
  exact (RowOperands.route_congr same _ _ _ rfl).trans address

/-- What a place a reference selects is: a part of the type `v`, or a word. -/
def PlaceAt (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (v : Ty) (q : Place) : Prop :=
  RowEdit.addressTy tc s rt q = some v ∨ (v = tc.word ∧ RowEdit.wordPos tc s rt q = true)

omit [DecidableEq Ty] in
/-- What holds places holds a selection. -/
theorem held_selection {held : Held} {ts : List Place} (places : held.targets = some ts) : ∃ x, held.sel? = some x := by
  cases held with
  | owned => cases places
  | ref q => exact ⟨.one q, rfl⟩
  | range b es => exact ⟨.elems b es, rfl⟩

omit [DecidableEq Ty] in
theorem PlaceAt.rooted {v : Ty} {q : Place} (h : PlaceAt tc s rt v q) : ∃ T, rt q.root = some T :=
  RowEdit.Placed.rooted (h.imp (fun ty => ⟨v, ty⟩) (·.2))

theorem typed_places {t : Ty} {sel : Sel} (h : RowEdit.selectionTyped tc s rt t sel = true) :
    ∃ v, placeTy tc t sel = some v ∧ ∀ q ∈ sel.places, RowEdit.addressTy tc s rt q = some v := by
  cases sel with
  | one q =>
    simp only [RowEdit.selectionTyped, beq_iff_eq] at h
    refine ⟨t, rfl, fun z hz => ?_⟩
    rw [List.mem_singleton.mp hz]
    exact h
  | elems base es =>
    simp only [RowEdit.selectionTyped, Bool.and_eq_true] at h
    obtain ⟨store, ok⟩ := h
    cases hst : RowEdit.storageAt tc s rt base with
    | none => simp [hst] at store
    | some ut =>
      have both : tc.elem ut = tc.rangeElem? t ∧ tc.keyed ut = (tc.entryView t).isSome := by
        simpa [hst] using store
      have hel := both.1
      obtain ⟨hbase, np, e, he⟩ := RowEdit.storage_facts hst
      refine ⟨e, hel.symm.trans he, fun z hz => ?_⟩
      simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
      rw [ok.1 z hz]
      exact addressTy_below hbase (route_slot np he)

/-- The places a reference selects are parts of its type or words. -/
theorem placed_places {t : Ty} {sel : Sel} (h : RowEdit.selectionPlaced tc s rt t sel = true) :
    ∃ v, placeTy tc t sel = some v ∧ ∀ q ∈ sel.places, PlaceAt tc s rt v q := by
  cases sel with
  | one q =>
    refine ⟨t, rfl, fun z hz => ?_⟩
    rw [List.mem_singleton.mp hz]
    exact selectionPlaced_one.mp h
  | elems base es =>
    rw [selectionPlaced_elems] at h
    obtain ⟨v, hv, each⟩ := typed_places h
    exact ⟨v, hv, fun q hq => .inl (each q hq)⟩

/-- A selection's places and its base lie under one root, so they lie outside
the activation together. -/
theorem all_outside {t : Ty} {sel : Sel} {act : ActId} (h : RowEdit.selectionPlaced tc s rt t sel = true)
    {q : Place} (hq : q ∈ sel.places) (out : outsideAct act q = true) :
    (sel.places.all (outsideAct act) && sel.base?.all (fun b => outsideAct act b.toPlace)) = true := by
  have same : ∀ y : Place, y.root = q.root → outsideAct act y = true := by
    intro y hy
    unfold outsideAct at out ⊢
    rw [hy]
    exact out
  cases sel with
  | one p =>
    have e : q = p := List.mem_singleton.mp hq
    simp [Sel.places, Sel.base?, same p (by rw [e])]
  | elems base es =>
    simp only [selectionPlaced_elems, RowEdit.selectionTyped, Bool.and_eq_true] at h
    have ok := h.2
    simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    have root : ∀ y ∈ es, y.root = base.root := by
      intro y hy
      rw [ok.1 y hy]
      rfl
    have hq' : q ∈ es := hq
    simp only [Sel.places, Sel.base?, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun y hy => same y ((root y hy).trans (root q hq').symm), same base (root q hq').symm⟩

end Selections

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Use the recorded event and its own snapshot, including for a temporary
binding overwritten before the end of the row. Membership in the typing
inputs identifies a candidate head. Its lifetime is a separate obligation. -/
theorem recorded_position (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    {i : Nat} {name : String} {ts : List Place} {support : RefSupport} {o : ObjId}
    {x : RowAccess d.toRowRun} {z : Sel}
    (split : d.node.evs = pre ++ e :: post) (slot : e.boundRefs[i]? = some name)
    (source : x.sourceAt pre e i name ts support)
    (picked : recordSel ts support.base = some z) (root : z.storage.root = .frozen o) :
    ∃ s p T, d.snapshot (d.captures pre).accesses = some s ∧
      e.formedPlace d.context name = some p ∧ d.b.decl? name = some (T, .ref) ∧
      ∃ q k t, (q ∈ support.selectors ∨
        RowEdit.inheritedFrozen s d.f.act (d.captures pre).refs p = true ∧ q ∈ RowEdit.callerPaths s) ∧
        EntriesTyped.PositionAt d.R.tc s (d.R.rootTy d.st.frames s) q k t T z := by
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
  obtain ⟨_, _, _, s', z', reads, snap, capture, pick, keys⟩ := source
  have atCut := (d.toRowRun.position_of_boundary pre s prior cut).2.2.2.1
  have eq := Option.some.inj (snap.symm.trans atCut)
  subst s'
  have same := Option.some.inj (pick.symm.trans picked)
  subst z'
  obtain ⟨p, sel, _, place, captured, _, _, ⟨T, decl, typed⟩, _⟩ :=
    d.toRowRun.formation_checked split cut name (List.mem_of_getElem? slot)
  have eqSel : sel = z := congrArg (fun y : Store × Sel × List (Nat × Place) => y.2.1)
    (Option.some.inj (captured.symm.trans capture))
  subst sel
  obtain ⟨_, path, _⟩ := cut.2.2
  obtain ⟨q, mem, k, t, head, replay⟩ :=
    replay_position (hs := RowEdit.writtenHeads d.context (d.R.val d.m d.f) d.m.store s d.f.act
      (d.captures pre).refs (d.captures pre).selectors p) (d.contents path) (placed_of_source typed) root
  refine ⟨s, p, T, snap, place, decl, q, k, t, ?_, head, replay⟩
  obtain ⟨p', place', resolved⟩ := capture_selection_place capture
  obtain rfl := Option.some.inj (place.symm.trans place')
  have bound : name ∈ d.node.evs.flatMap Ev.boundRefs :=
    List.mem_flatMap.mpr ⟨e, by simp [split], List.mem_of_getElem? slot⟩
  rw [d.toRowRun.formation_heads cut bound resolved] at mem
  rcases List.mem_append.mp mem with ordinary | caller
  · left
    rw [keys]
    exact StateLanding.captureSelectors_supports place capture (List.mem_append.mp ordinary)
  · split at caller
    · rename_i inherited
      exact .inr ⟨inherited.2, caller⟩
    · cases caller

theorem waiting_none (d : RowRun C P Ty) (noBegin : d.node.beginsAtomic = false) :
    d.ctl.waitingBinder d.node = [] := by
  unfold Control.waitingBinder
  split
  · split
    · rename_i h
      simp [Node.beginsAtomic, h] at noBegin
    · rfl
  · rfl

/-! ## The boundary before a formation -/

/-- What the row and `BoundaryShaped` give at the boundary `pre`, in store
`s`, before an event of a node that begins no statement. -/
structure Before (d : RowInput C P Ty) (pre : List (Ev Ty)) (s : Store) : Prop where
  cut : ∃ prior, d.boundary pre s prior
  noBegin : d.node.beginsAtomic = false
  types : d.R.rootTy d.st.frames s = RowKept.startTy d
  params : ∀ n, rootSel s d.f.act (.refParam n) = rootSel d.m.store d.f.act (.refParam n)
  outside : passedRefsOutside s d.f.act = true
  roots : RootsExist s
  consts : ConstantsKept.ConstsSame d.m.store s
  live : liveFit d.R.tc s d.b d.f.act [] (d.captures pre).input = true
  entries : entryTargetsFit d.R.tc s d.b d.f.act [] = true
  opened : ∀ x t q, x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) →
    boundState d.m.store d.f.act x = some q → holdsFitExcept d.R.tc s t q [] = true

theorem advance_roots {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) (hs : RootsExist s) : RootsExist t := by
  cases adv with
  | read => exact hs
  | consume _ hd _ hp => exact hs.of_access hd hp
  | write _ hd hp => exact hs.of_access hd hp
  | @claim _ _ _ _ _ _ value _ _ hd _ _ hp =>
    cases value with
    | none => simp only [Option.some.injEq] at hp; subst hp; exact hs
    | some _ => exact hs.of_access hd hp

theorem advance_consts {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) : ConstantsKept.ConstsSame s t := by
  rcases RowKept.edit_of_advance adv with eq | ⟨_, edit, nc⟩
  · rw [eq]
    exact ConstantsKept.ConstsSame.refl _
  · rcases edit with eq | ⟨w, hp⟩
    · rw [eq]
      exact ConstantsKept.ConstsSame.refl _
    · refine ConstantsKept.Store.put_consts hp ?_
      cases h : a.place.root with
      | constant c => exact absurd h (nc c)
      | _ => rfl

theorem advance_acts {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) : t.acts = s.acts := by
  rcases RowKept.edit_of_advance adv with eq | ⟨_, edit, _⟩
  · rw [eq]
  · exact edit.acts.symm

/-- A row begins and ends no activation. -/
theorem row_acts {r : StrandReach} {row : Row P} {initial final : Store} {evs : List RowEvent} {ctl : Control P}
    (ok : execRow r row initial [] = .ok final evs ctl) : final.acts = initial.acts := by
  refine execRow_induction r row initial final evs ctl ok (fun s _ => s.acts = initial.acts) rfl ?_
  intro _ _ _ _ _ _ _ _ step _ ih
  exact (advance_acts step).trans ih

theorem access_index (d : RowRun C P Ty) (x : RowAccess d) :
    (RowEvent.accesses x.prior).length < (RowEvent.accesses d.events).length := by
  obtain ⟨pre, e, sa, position⟩ := x.positions.1
  rw [d.access_count]
  exact (List.getElem?_eq_some_iff.mp (x.static_at position)).1

/-- The row keeps the store's activations. -/
theorem acts_before (d : RowRun C P Ty) (x : RowAccess d) : x.before.acts = d.m.store.acts :=
  d.prefix_invariant (Q := fun u => u.acts = d.m.store.acts) rfl
    (fun y before => (advance_acts y.advance).trans before) _ (Nat.le_of_lt (access_index d x)) x.path rfl

theorem acts_boundary (d : RowRun C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) : s.acts = d.m.store.acts :=
  d.boundary_invariant (Q := fun u => u.acts = d.m.store.acts) rfl
    (fun y before => (advance_acts y.advance).trans before) cut

theorem boundaryHoles_nil (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) : boundaryHoles d pre = [] := by
  unfold boundaryHoles
  rw [ite_eq_left (by simp [split])]

/-- The accesses before the node's end are the row's. -/
private theorem captures_total (d : RowInput C P Ty) :
    (d.captures d.node.evs).accesses = (RowEvent.accesses d.events).length :=
  (d.capturePositions d.node.evs).2.1.trans d.access_count.symm

/-- At every event boundary the entry targets are those the row began with,
and the references the store holds are well formed. -/
theorem refs_at {d : RowInput C P Ty} {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) :
    (∀ n, rootSel s d.f.act (.refParam n) = rootSel d.m.store d.f.act (.refParam n)) ∧
      heldWellFormed s d.f.act = true := by
  have snap : d.snapshot (d.captures pre).accesses = some s :=
    (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  have refs := rowPrefixReferencesFromInput C P Ty d d.toRowRun.source_records
  have le : (d.captures pre).accesses ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨tail, ht⟩ := cut.1
    have h := RowShares.accesses_le d.toRowRun pre tail
    rw [ht, captures_total] at h
    exact h
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · obtain ⟨y, hy⟩ := d.toRowRun.access_at _ lt
    have here : d.snapshot (RowEvent.accesses y.prior).length = some y.before := y.path.storeBefore
    rw [hy, snap] at here
    have same : s = y.before := Option.some.inj here
    rw [same]
    exact refs.1 y
  · have last : d.snapshot (d.captures d.node.evs).accesses = some d.store :=
      (d.toRowRun.position_of_boundary _ _ _ d.finalBoundary).2.2.2.1
    rw [captures_total, ← eq, snap] at last
    obtain rfl := Option.some.inj last
    exact refs.2

/-- A boundary with no pending destination, of a node that begins no
statement. -/
theorem before_none {d : RowInput C P Ty} {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (none_ : boundaryHoles d pre = []) (cut : d.boundary pre s prior) (noBegin : d.node.beginsAtomic = false)
    (shaped : BoundaryShaped d pre s) : Before d pre s := by
  obtain ⟨params, held⟩ := refs_at cut
  obtain ⟨_, roots, _⟩ := d.reached.2.2.1.placed
  obtain ⟨live, entries, opened⟩ := shaped
  rw [none_] at live entries opened
  exact {
    cut := ⟨prior, cut⟩
    noBegin
    types := RowShares.boundary_types d noBegin cut
    params
    outside := (Bool.and_eq_true_iff.mp held).1
    roots := d.toRowRun.boundary_invariant (Q := RootsExist) roots (fun x h => advance_roots x.advance h) cut
    consts := d.toRowRun.boundary_invariant (Q := ConstantsKept.ConstsSame d.m.store) (ConstantsKept.ConstsSame.refl _)
      (fun x h => h.trans (advance_consts x.advance)) cut
    live, entries, opened }

/-- The boundary before an event of a node that begins no statement. -/
theorem before_at {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ e :: post)
    (cut : d.boundary pre s prior) (noBegin : d.node.beginsAtomic = false) (shaped : BoundaryShaped d pre s) :
    Before d pre s :=
  before_none (boundaryHoles_nil d split) cut noBegin shaped

theorem before_of (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} {name : String} (split : d.node.evs = pre ++ e :: post)
    (cut : d.boundary pre s prior) (bound : name ∈ e.boundRefs) (shaped : BoundaryShaped d pre s) :
    Before d pre s :=
  before_at split cut (RowShares.begins_none d.toRowRun (by simp [split]) bound) shaped

section Before

variable {d : RowInput C P Ty} {pre : List (Ev Ty)} {s : Store}

/-- A reached entry target fits its type at the boundary and keeps the
position it had on entry. -/
theorem entry_at (F : Before d pre s) {l : Place} (hl : l ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ t, holdsFitExcept d.R.tc s t l [] = true ∧
      placeTyped d.R.tc s (d.R.rootTy d.st.frames s) t l = true := by
  obtain ⟨p, tp, v, hp, row, saved, hz⟩ := EntryOccupancy.entry_parts d hl
  have fit : selFitsExcept d.R.tc s [] tp (rootSel d.m.store d.f.act (.refParam p)) = true := by
    have h := List.all_eq_true.mp F.entries _ hp
    rw [← F.params p]
    simpa [row] using h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have ok := List.all_eq_true.mp (EntriesTyped.inputFacts d).2.1 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, row, Bool.not_true, Bool.false_or] at ok
  have bt := ok
  have keep : ∀ t, placeTyped d.R.tc d.m.store (RowKept.startTy d) t l = true →
      placeTyped d.R.tc s (d.R.rootTy d.st.frames s) t l = true := by
    intro t h
    obtain ⟨prior, cut⟩ := F.cut
    rw [F.types]
    refine d.toRowRun.boundary_invariant
      (Q := fun u => placeTyped d.R.tc u (RowKept.startTy d) t l = true) h (fun x before => ?_) cut
    rcases RowKept.edit_of_advance x.advance with eq | ⟨wr, edit, nc⟩
    · rw [← eq]
      exact before
    · exact edit.place (EntriesTyped.protected_write d row saved hz h x wr nc) before
  cases v with
  | owned _ => simp [Held.targets] at hz
  | ref q ks =>
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at hz
    subst hz
    have s1 : rootSel d.m.store d.f.act (.refParam p) = some (.one l) := by simp [rootSel, saved]
    rw [s1] at fit
    refine ⟨tp, fit, keep tp ?_⟩
    rcases Bool.or_eq_true_iff.mp bt with bt | word
    · exact placeTyped_of_typed (by simpa only [bindingTyped, saved] using bt)
    · obtain ⟨_, _, held, word⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
      rw [saved] at held
      cases held
      exact placeTyped_of_word word
  | range base es ks =>
    simp only [Held.targets, Option.getD_some] at hz
    have s1 : rootSel d.m.store d.f.act (.refParam p) = some (.elems base es) := by simp [rootSel, saved]
    rw [s1] at fit
    cases he : d.R.tc.rangeElem? tp with
    | none => simp [selFitsExcept, he] at fit
    | some e =>
      have el := EntriesTyped.elem_of_rangeElem he
      refine ⟨e, ?_, keep e ?_⟩
      · simp only [selFitsExcept, he, List.all_eq_true] at fit
        exact fit l hz
      · rcases Bool.or_eq_true_iff.mp bt with bt | word
        · simp only [bindingTyped, saved, el, List.all_eq_true] at bt
          exact placeTyped_of_typed (bt l hz)
        · obtain ⟨_, _, held, _⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
          rw [saved] at held
          cases held

/-- The open statement's state fits, at the boundary, the type the stack
gives its object there: a row that begins no statement keeps that type to its
end, where `openStateRootTyped` gives it. -/
theorem open_at (F : Before d pre s) {l : Place}
    (hl : l ∈ d.b.openState d.j d.m.store d.f.act) :
    ∃ t o, l = ⟨.state o, []⟩ ∧ d.R.rootTy d.st.frames s l.root = some t ∧
      holdsFitExcept d.R.tc s t l [] = true := by
  obtain ⟨y, o, hb, binder, hs, rfl, _⟩ := OpenStateRootTyped.opened_binding d.toRowRun hl
  obtain ⟨t, hd⟩ := RowEditEvents.atomic_ref d.toRowRun binder
  refine ⟨t, o, rfl, ?_, F.opened y t _ hb hd hs⟩
  have last := openStateRootTypedFromInput C P Ty d y t _ hb hd hs
  rw [F.types]
  exact (congrFun (RowShares.boundary_types d F.noBegin d.finalBoundary) (.state o)).symm.trans last

/-- The entry target of a reached reference parameter is among the row's
reached entry targets. -/
theorem entry_mem {n : String} {x : Sel} (hs : rootSel d.m.store d.f.act (.refParam n) = some x)
    {p : RPlace Ty} (slot : slotRootTyped d.b p = true) (root : p.root = .refParam n) {z : Place}
    (hz : z ∈ x.places) : z ∈ rowHoles d.m.store d.b d.f.act [] := by
  simp only [slotRootTyped, root, Bool.and_eq_true, beq_iff_eq] at slot
  obtain ⟨row, found⟩ := slot
  obtain ⟨⟨m, t, k⟩, hf, hk⟩ := Option.map_eq_some_iff.mp found
  have mem := List.mem_of_find?_eq_some hf
  have nm : m = n := by simpa using List.find?_some hf
  have hk' : k = .ref := hk
  subst nm
  subst hk'
  unfold rowHoles
  rw [List.nil_append]
  refine List.mem_flatMap.mpr ⟨_, mem, ?_⟩
  obtain ⟨ks, saved⟩ := rootSel_param hs
  cases x <;> simpa [row, heldTargets, saved, Held.targets, Sel.places] using hz

/-- At or under a reached entry target or the open statement's state, a place
that holds a value fits its address type. -/
theorem restart_outside (F : Before d pre s) (r : Root) :
    Restart d.R.tc s (d.R.rootTy d.st.frames s) (fun q => q.root = r)
      (rowEntryTargets d.m.store d.b d.f.act d.j) := by
  intro q u _ pq held tq ex
  have law := RowEditAccess.lawful d
  obtain ⟨l, hl, cov⟩ := covers_of_exempt ex
  by_cases hc : ∃ c, q.root = .constant c
  · obtain ⟨c, hcq⟩ := hc
    obtain ⟨T, hT⟩ := root_typed tq
    rw [hcq] at hT
    have ta : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) ⟨.constant c, []⟩ = some T := by
      simp [RowEdit.addressTy, hT, RowEdit.route]
    exact project law (constant_fit_of d F.consts hT) ta tq
      (ov_covers_iff.mpr ⟨hcq, List.nil_prefix⟩) (ancestors pq) held
  have hl' : l ∈ rowHoles d.m.store d.b d.f.act [] ++ d.b.openState d.j d.m.store d.f.act := hl
  rcases List.mem_append.mp hl' with hE | hO
  · obtain ⟨tl, fl, tyl⟩ := entry_at F hE
    have nc : ∀ c, l.root ≠ .constant c := fun c eq => hc ⟨c, (ov_covers_iff.mp cov).1.trans eq⟩
    have ta := address_of_placed nc tyl tq cov
    exact project law fl ta tq cov (ancestors pq) held
  · obtain ⟨tl, o, rfl, hT, fl⟩ := open_at F hO
    have ta : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) ⟨.state o, []⟩ = some tl := by
      simp [RowEdit.addressTy, hT, RowEdit.route]
    exact project law fl ta tq cov (ancestors pq) held

end Before

/-! ## Where a formation starts -/

/-- The selection a written place's steps start from. -/
def Origin (d : RowInput C P Ty) (s : Store) (a : AState Ty) (p : RPlace Ty) (x : Sel) : Prop :=
  (∃ n, p.root = .refParam n ∧ rootSel d.m.store d.f.act (.refParam n) = some x) ∨
  (∃ n, p.root = .binding n ∧ .deref ∉ p.steps ∧ x = .one (Place.binding d.f.act n)) ∨
  (∃ c, p.root = .constant c ∧ x = .one ⟨.constant c, []⟩) ∨
  ∃ g ∈ a.holders, g.invalid = none ∧ holderOf d.context p = some g.name ∧
    (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x

/-- A written place's selection comes by its written steps from one of the four
starts, where the records name what a valid reference holds (`lookup`). -/
theorem start (d : RowInput C P Ty) {s : Store} {prior : List RowEvent} {a : AState Ty}
    {p : RPlace Ty} {z : Sel} {rt' : Root → Option Ty}
    (lookup : ∀ name x, (s.root? (.binding d.f.act name)).bind Held.sel? = some x →
      (boundSoFar d.f.act prior).lookup name = none ∨ (boundSoFar d.f.act prior).lookup name = some (some x))
    (held : ∀ g ∈ a.holders, g.invalid = none →
      ∃ x, (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x)
    (ready : FirstEvent.Ready d.context a p) (noPart : namesPart p = false)
    (noState : ∀ x, p.root ≠ .state x)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s rt' d.f.act
      (boundSoFar d.f.act prior) p = some z) :
    ∃ (ss : List (StepR Ty)) (x : Sel), (∀ t w, StepR.part t w ∉ ss) ∧
      ss.foldl (fun o b => o.bind fun y =>
        RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s rt' y b) (some x) = some z ∧
      Origin d s a p x ∧ ss = (writtenSteps d.context p).2 := by
  have part : ∀ t w, StepR.part t w ∉ p.steps := by
    intro t w mem
    have bad : namesPart p = true := by
      unfold namesPart
      exact List.any_eq_true.mpr ⟨_, mem, rfl⟩
    rw [noPart] at bad
    cases bad
  have nd := RowBinding.fresh_suffix fresh
  cases ref : holderOf d.context p with
  | none =>
    have plain : .deref ∉ p.steps := by simpa [writtenSteps, ref] using nd
    unfold RowEdit.fresh at fresh
    rw [RowBinding.direct_resolution plain] at fresh
    cases hs : rootSel (formationStore d.m.store s d.f.act p.root) d.f.act p.root with
    | none =>
      rw [hs] at fresh
      exact absurd (fresh.symm.trans (fold_none p.steps)) (by simp)
    | some x =>
      rw [hs] at fresh
      refine ⟨p.steps, x, part, fresh, ?_, by simp [writtenSteps, ref]⟩
      cases hr : p.root with
      | refParam n =>
        rw [hr] at hs
        exact .inl ⟨n, hr, by simpa only [formationStore, rootSel, Store.root?_setRoot_self] using hs⟩
      | binding n =>
        rw [hr] at hs
        simp only [rootSel, Option.some.injEq] at hs
        exact .inr (.inl ⟨n, hr, plain, hs.symm⟩)
      | constant c =>
        rw [hr] at hs
        simp only [rootSel, Option.some.injEq] at hs
        exact .inr (.inr (.inl ⟨c, hr, hs.symm⟩))
      | state n => exact absurd hr (noState n)
  | some name =>
    obtain ⟨g, found, valid⟩ := ready.1 name ref
    have named : g.name = name := by simpa using List.find?_some found
    subst name
    obtain ⟨x, heldAt⟩ := held g (List.mem_of_find?_eq_some found) valid
    obtain ⟨ss, rfl, isRef⟩ := RowBinding.holder_shape ref
    refine ⟨ss, x, fun t w h => part t w (List.mem_cons_of_mem _ h), ?_,
      .inr (.inr (.inr ⟨g, List.mem_of_find?_eq_some found, valid, ref, heldAt⟩)), by simp [writtenSteps, ref]⟩
    rcases lookup _ _ heldAt with missing | captured
    · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, missing, heldAt] using fresh
    · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, captured] using fresh

/-! ## The selected places at the boundary -/

theorem holes_eq (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) (noBegin : d.node.beginsAtomic = false) (name : String) :
    boundarySelectionHoles d pre name = rowEntryTargets d.m.store d.b d.f.act d.j := by
  unfold boundarySelectionHoles
  rw [boundaryHoles_nil d split, waiting_none d.toRowRun noBegin]
  rfl

omit [DecidableEq Ty] in
/-- A place that fits its type under no hole of its own holds an owned value. -/
theorem owns_of_fit {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place} {L : List Place}
    (h : holdsFitExcept tc s t q L = true) (no : (exemptUnder q L).contains [] = false) : s.ownsValue q = true := by
  obtain ⟨v, hg, _⟩ := holdsFit_get h no
  simp [Store.ownsValue, hg]

/-- At the boundary, in store `s`, a place whose root has a type exists and
fits its address type but under some holes, and at or under one of these a step
from its root reads the place's own fit. A whole root holds an owned value.
Outside the activation the holes are the reached entry targets and the open statement's state. -/
def Grounded (d : RowInput C P Ty) (s : Store) (z : Place) : Prop :=
  (∃ T, d.R.rootTy d.st.frames s z.root = some T) →
    ∃ K, (outsideAct d.f.act z = true → K = rowEntryTargets d.m.store d.b d.f.act d.j) ∧
      Restart d.R.tc s (d.R.rootTy d.st.frames s) (fun q => q.root = z.root) K ∧
      FormedFit.Good d.R.tc s (d.R.rootTy d.st.frames s) K z ∧ (z.path = [] → s.ownsValue z = true)

/-- A freshly written step hands `Grounded` to each place it selects. -/
theorem Grounded.step {d : RowInput C P Ty} {s : Store} {q : Place} {a : StepR Ty} {z : Sel}
    (parent : RowEdit.parentFits d.R.tc s (d.R.rootTy d.st.frames s) (.one q) a = true)
    (bound : (Sel.one q).stepBound d.R.tc (d.R.val d.m d.f) s a = true)
    (shape : (Sel.one q).stepShaped d.R.tc (d.R.val d.m d.f) s a = true)
    (sel : selStep d.R.tc (d.R.val d.m d.f) s (.one q) a = some z) (part : ∀ t w, a ≠ .part t w)
    (start : Grounded d s q) : ∀ y ∈ z.places, Grounded d s y := by
  intro y hy rooted
  by_cases inside : a = .content
  · subst inside
    simp only [selStep] at sel
    split at sel
    · obtain rfl := Option.some.inj sel
      obtain rfl := List.mem_singleton.mp hy
      obtain ⟨_, impossible⟩ := rooted
      cases impossible
    · cases sel
  have root : y.root = q.root := by
    rcases child parent shape sel hy part inside with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  rw [root] at rooted
  obtain ⟨K, out, again, good⟩ := start rooted
  refine ⟨K, fun h => out (by unfold outsideAct at h ⊢; rw [← root]; exact h), by rw [root]; exact again, ?_, ?_⟩
  · exact (next (RowEditAccess.lawful d) (F := fun x => x.root = q.root) (fun _ _ h => h) (R := True)
    (fun _ eq => by
      obtain ⟨_, ty⟩ := rooted
      rw [← eq] at ty
      cases ty) (fun _ => again)
    (fun _ => ⟨trivial, good.1⟩) parent bound shape sel part y hy root).2
  · intro empty
    rcases child parent shape sel hy part inside with
      ⟨_, _, _, rfl, _⟩ | ⟨ws, _, _, rfl, _, word⟩ | ⟨_, _, rfl, _⟩
    · simp [Place.below] at empty
    · rcases word with word | ⟨i, rfl, _⟩
      · exact (wordPath_ne word (List.append_eq_nil_iff.mp empty).2).elim
      · simp [Place.below] at empty
    · simp [Place.below] at empty

/-- A formation's written steps start, at the boundary before its event, from
grounded places, by one of the four starts. -/
theorem selected_start (d : RowInput C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} {s : Store} {prior : List RowEvent} {name : String} {p : RPlace Ty} {sel : Sel}
    {rt : Root → Option Ty}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) (F : Before d pre s)
    (selected : BoundarySelected d pre s prior) (occupied : RowOccupied.BoundaryOccupied d pre s)
    (bound : name ∈ e.boundRefs) (place : e.formedPlace d.context name = some p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s rt d.f.act
      (boundSoFar d.f.act prior) p = some sel) :
    ∃ (ss : List (StepR Ty)) (x : Sel), (∀ t w, StepR.part t w ∉ ss) ∧
      ss.foldl (fun o b => o.bind fun y =>
        RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s rt y b) (some x) = some sel ∧
      Origin d s (d.captures pre).input p x ∧ ss = (writtenSteps d.context p).2 ∧ ∀ z ∈ x.places, Grounded d s z := by
  have law := RowEditAccess.lawful d
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨ready, noPart⟩ := RowOccupied.formed_ready (RowBinding.event_clean (d := d) split) bound place
  have typed : evTyped d.context.tc d.R.prog d.fn d.context.body e = true :=
    (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  obtain ⟨p0, sameRoot, slot⟩ := RowOccupied.formed_root_typed (c := d.context) typed place
  have slot' : slotRootTyped d.b p0 = true := slot
  have noState : ∀ x, p.root ≠ .state x := by
    intro x eq
    simp [slotRootTyped, sameRoot.trans eq] at slot'
  obtain ⟨ss, x0, part, fold, origin, steps_⟩ := start d (fun _ _ => RowBinding.bound_lookup cut)
    (fun g gm valid => by
      obtain ⟨w, chosen, _⟩ := selected g gm valid
      obtain ⟨x, hx⟩ := held_selection chosen.places
      exact ⟨x, by rw [chosen.root]; exact hx⟩) ready noPart noState fresh
  refine ⟨ss, x0, part, fold, origin, steps_, fun z hz rooted => ?_⟩
  -- the selection a valid reference starts a formation with
  have through : ∀ g ∈ (d.captures pre).input.holders, g.invalid = none →
      (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0 →
      ∃ w t, RowSelected d.toRowRun g s prior w ∧ w.targets = x0.places ∧ w.held.sel? = some x0 ∧
        d.b.decl? g.name = some (t, .ref) ∧
        RowEdit.selectionPlaced d.R.tc s (d.R.rootTy d.st.frames s) t x0 = true ∧
        ((x0.places.all (outsideAct d.f.act) && x0.base?.all (fun b => outsideAct d.f.act b.toPlace)) = true →
          heldFits d.R.lent d.R.tc s (rowEntryTargets d.m.store d.b d.f.act d.j) d.b g.name w.held = true) := by
    intro g gm valid hx0
    obtain ⟨w, held, _, fits, _⟩ := selected g gm valid
    have stored := held.root
    rw [stored, Option.bind_some] at hx0
    have nf : w.held.intoFrozen = false := by
      refine Bool.eq_false_iff.mpr fun inside => ?_
      obtain ⟨x, eq, fx⟩ := RowBinding.frozen_start inside
      rw [eq] at stored hx0
      have sibs := RowBinding.stored_sibs (RowBinding.boundary_ranges cut) stored
      have same : x = x0 := Option.some.inj (by cases x <;> exact hx0)
      subst x
      have atZ := (ov_place_frozen sibs hz).trans fx
      obtain ⟨_, ty⟩ := rooted
      cases r : z.root <;> simp [r, Root.isFrozen] at atZ
      rw [r] at ty
      cases ty
    have chosen := held.selected nf
    obtain ⟨t, x, hd, hs, ty⟩ := qualified_placed chosen.2.1
    obtain rfl : x = x0 := Option.some.inj (hs.symm.trans hx0)
    obtain ⟨ht, hb⟩ := held_parts hs
    have targets : w.targets = x.places := Option.some.inj (chosen.places.symm.trans ht)
    refine ⟨w, t, chosen, targets, hs, hd, ty, fun outs => ?_⟩
    rw [holes_eq d split F.noBegin] at fits
    apply fits
    rw [targets, hb]
    exact outs
  -- a place of it that qualifies is a filled slot
  have filled : ∀ g ∈ (d.captures pre).input.holders, g.invalid = none →
      (s.root? (.binding d.f.act g.name)).bind Held.sel? = some x0 → ∀ z ∈ x0.places, RowOccupied.Qualifies d z →
      slotFilled d.R.tc s (d.R.rootTy d.st.frames s) z = true := by
    intro g gm valid hx0 z hz qual
    obtain ⟨held, ts, root, targets, each⟩ := occupied g gm valid
    rw [root] at hx0
    have eq : ts = x0.places := Option.some.inj (targets.symm.trans (held_parts (held := held) hx0).1)
    exact each z (by rw [eq]; exact hz) qual
  cases out : outsideAct d.f.act z with
  | false =>
    obtain ⟨n, hr⟩ : ∃ n, z.root = .binding d.f.act n := by
      unfold outsideAct at out
      cases hr : z.root with
      | binding a n =>
        simp only [hr, bne_eq_false_iff_eq] at out
        exact ⟨n, by rw [out]⟩
      | _ => simp [hr] at out
    obtain ⟨T, hT⟩ := rooted
    rw [hr] at hT
    have declT := own_of_typed d hT
    have hown : d.b.isOwn n = true := by simp [Body.isOwn, declT]
    have whole : n ∈ (d.captures pre).input.live →
        holdsFitExcept d.R.tc s T (Place.binding d.f.act n) [] = true := by
      intro live
      have bf := List.all_eq_true.mp F.live n live
      simpa only [declT] using bf
    have ta : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) (Place.binding d.f.act n) = some T := by
      simp [RowEdit.addressTy, Place.binding, hT, RowEdit.route]
    have again : n ∈ (d.captures pre).input.live →
        Restart d.R.tc s (d.R.rootTy d.st.frames s) (fun q => q.root = .binding d.f.act n)
          [⟨.binding d.f.act n, []⟩] :=
      fun live q' u' hr pq held tq' _ =>
        project law (whole live) ta tq' (ov_covers_iff.mpr ⟨hr, List.nil_prefix⟩) (ancestors pq) held
    suffices n ∈ (d.captures pre).input.live ∧
        FormedFit.Good d.R.tc s (d.R.rootTy d.st.frames s) [⟨.binding d.f.act n, []⟩] z by
      rw [hr]
      refine ⟨_, fun h => (Bool.false_ne_true h).elim, again this.1, this.2, fun empty => ?_⟩
      have eq : z = Place.binding d.f.act n := by
        show (⟨z.root, z.path⟩ : Place) = ⟨.binding d.f.act n, []⟩
        rw [hr, empty]
      obtain ⟨v, hv⟩ := EntriesTyped.occupied (whole this.1)
      rw [eq]
      simp [Store.ownsValue, hv]
    have ex : ∀ v, holdsFitExcept d.R.tc s v z [⟨.binding d.f.act n, []⟩] = true := fun _ =>
      holdsFit_of_exempt (RowKept.exempt (List.mem_singleton_self _)
        (ov_covers_iff.mpr ⟨hr, List.nil_prefix⟩))
    rcases origin with ⟨m, root, hs⟩ | ⟨m, root, plain, rfl⟩ | ⟨c, root, rfl⟩ | ⟨g, gm, valid, _, hx⟩
    · exfalso
      have o := entry_outside d
        (List.mem_append_left _ (entry_mem hs slot' (sameRoot.trans root) hz))
      simp [outsideAct, hr] at o
    · have ez : z = Place.binding d.f.act m := List.mem_singleton.mp hz
      have em : m = n := by
        rw [ez] at hr
        exact (Root.binding.inj hr).2
      subst em
      have noDeref : p.steps.contains .deref = false := by
        cases h : p.steps.contains .deref with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp h) plain
      have own : ownRoot d.context p = some m := by
        have hown' : d.context.body.isOwn m = true := hown
        simp only [ownRoot, root, hown', noDeref, Bool.not_false, Bool.and_self, ite_true]
      have live := ready.2 m own
      obtain ⟨v, hv⟩ := EntriesTyped.occupied (whole live)
      exact ⟨live, .of_both (.inl (by rw [ez]; simp [Store.holds, hv]))
        fun v' => ⟨by rw [ez]; exact value_exists F.roots hv, ex v'⟩⟩
    · rw [List.mem_singleton.mp hz] at hr
      cases hr
    · obtain ⟨w, _, chosen, targets, _⟩ := through g gm valid hx
      have hz' : z ∈ w.targets := by rw [targets]; exact hz
      have good := RowEdit.prefix_good (d := d.toRowRun) cut.1
      have resolved := (good.holders.paths g gm w.loc chosen.member).known
      have lroot := local_root F.outside resolved chosen.selection hz' hr
      have here := (d.toRowRun.capturePositions pre).2.2.1
      have live : n ∈ (d.captures pre).input.live := by
        have all := validRootsLiveAfterPrefix C P Ty d.R d.fn d.j d.b d.whole d.input pre (e :: _)
          d.reached.1.1 d.reached.1.2.1 d.body d.atWhole d.state (d.whole_split split)
        rw [here] at gm ⊢
        exact all g gm valid w.loc chosen.member n lroot hown
      have inside : outsideAct d.f.act z = false := by simp [outsideAct, hr]
      exact ⟨live, .of_both (.inr (filled g gm valid hx z hz (.inl inside)))
        fun v' => ⟨List.all_eq_true.mp chosen.existsAt z hz', ex v'⟩⟩
  | true =>
    refine ⟨_, fun _ => rfl, restart_outside F z.root, ?_⟩
    rcases origin with ⟨m, root, hs⟩ | ⟨m, root, plain, rfl⟩ | ⟨c, root, rfl⟩ | ⟨g, gm, valid, _, hx⟩
    · have mem := entry_mem hs slot' (sameRoot.trans root) hz
      obtain ⟨_, fl, _⟩ := entry_at F mem
      obtain ⟨v, hv⟩ := EntriesTyped.occupied fl
      have here : s.holds z = true := by simp [Store.holds, hv]
      exact ⟨.of_both (.inl here) fun _ => ⟨value_exists F.roots hv,
        holdsFit_of_exempt (RowKept.exempt (List.mem_append_left _ mem) (ov_covers_refl _))⟩,
        fun _ => by simp [Store.ownsValue, hv]⟩
    · rw [List.mem_singleton.mp hz] at out
      simp [outsideAct, Place.binding] at out
    · rw [List.mem_singleton.mp hz]
      have rooted : ∃ T, d.R.rootTy d.st.frames s (.constant c) = some T := by
        obtain ⟨T, hT⟩ := rooted
        rw [List.mem_singleton.mp hz] at hT
        exact ⟨T, hT⟩
      obtain ⟨T, hT⟩ := rooted
      have fc := constant_fit_of d F.consts hT
      obtain ⟨w, hw⟩ := EntriesTyped.occupied fc
      have here : s.holds ⟨.constant c, []⟩ = true := by simp [Store.holds, hw]
      refine ⟨⟨fun v tv => ?_, fun word => ?_, .inl here⟩, fun _ => by simp [Store.ownsValue, hw]⟩
      · have eq : T = v := by simpa [RowEdit.addressTy, hT, RowEdit.route] using tv
        subst eq
        exact ⟨value_exists F.roots hw, holdsFit_mono (fun _ h => by simp at h) fc⟩
      · simp [RowEdit.wordPos] at word
    · obtain ⟨w, t, chosen, targets, hs, hd, ty, fits⟩ := through g gm valid hx
      have f := fits (all_outside ty hz out)
      unfold heldFits at f
      simp only [hd, hs, Bool.and_eq_true] at f
      obtain ⟨v, hv, each⟩ := selFits_iff.mp f.1
      obtain ⟨v', hv', addr⟩ := placed_places ty
      obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
      have both := And.intro (List.all_eq_true.mp chosen.existsAt z (by rw [targets]; exact hz)) (each z hz)
      have occ : s.ownsValue z = true ∨
          (slotFilled d.R.tc s (d.R.rootTy d.st.frames s) z = true ∧ z.path ≠ []) := by
        cases ex : (exemptUnder z (rowEntryTargets d.m.store d.b d.f.act d.j)).contains [] with
        | false => exact .inl (owns_of_fit (each z hz) ex)
        | true =>
          obtain ⟨l, hl, cov⟩ := covers_of_exempt ex
          by_cases same : l = z
          · subst same
            have hl' : l ∈ rowHoles d.m.store d.b d.f.act [] ++ d.b.openState d.j d.m.store d.f.act := hl
            rcases List.mem_append.mp hl' with hE | hO
            · obtain ⟨_, fl, _⟩ := entry_at F hE
              exact .inl (owns_of_fit fl (by simp [exemptUnder]))
            · obtain ⟨_, _, _, _, fl⟩ := open_at F hO
              exact .inl (owns_of_fit fl (by simp [exemptUnder]))
          · refine .inr ⟨filled g gm valid hx z hz (.inr ⟨l, hl, cov, same⟩), fun empty => same ?_⟩
            obtain ⟨root, path⟩ := ov_covers_iff.mp cov
            rw [empty] at path
            show (⟨l.root, l.path⟩ : Place) = ⟨z.root, z.path⟩
            rw [List.prefix_nil.mp path, empty, root]
      refine ⟨⟨fun v' tv => ?_, fun word => ?_, occ.imp PlaceFrame.owns_holds And.left⟩, fun empty =>
        occ.resolve_right fun slot => slot.2 empty⟩
      · rcases addr z hz with here | ⟨_, word⟩
        · obtain rfl : v = v' := Option.some.inj (here.symm.trans tv)
          exact both
        · have none := word_covers_none word tv
          rw [ov_covers_refl] at none
          cases none
      · rcases addr z hz with here | ⟨rfl, _⟩
        · have none := word_covers_none word here
          rw [ov_covers_refl] at none
          cases none
        · exact both

/-- Each place a formation selects, a part of a type or a word, exists at the
boundary before its event, a whole root holds an owned value there, and outside the activation
it fits that type but at the reached entry targets and the open statement's state. -/
theorem selected_good (d : RowInput C P Ty) {pre post : List (Ev Ty)}
    {e : Ev Ty} {s : Store} {prior : List RowEvent} {name : String} {p : RPlace Ty} {sel : Sel}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) (F : Before d pre s)
    (selected : BoundarySelected d pre s prior) (occupied : RowOccupied.BoundaryOccupied d pre s)
    (bound : name ∈ e.boundRefs) (place : e.formedPlace d.context name = some p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act prior) p = some sel) :
    ∀ q ∈ sel.places, ∀ u, PlaceAt d.R.tc s (d.R.rootTy d.st.frames s) u q →
      s.placeExists q = true ∧ (q.path = [] → s.ownsValue q = true) ∧ (outsideAct d.f.act q = true →
        holdsFitExcept d.R.tc s u q (rowEntryTargets d.m.store d.b d.f.act d.j) = true) := by
  intro q hq u tq
  have law := RowEditAccess.lawful d
  obtain ⟨ss, x0, part, fold, _, _, start⟩ := selected_start d split cut F selected occupied bound place fresh
  obtain ⟨K, out, good, whole⟩ : ∃ K, (outsideAct d.f.act q = true → K = rowEntryTargets d.m.store d.b d.f.act d.j) ∧
      FormedFit.Good d.R.tc s (d.R.rootTy d.st.frames s) K q ∧ (q.path = [] → s.ownsValue q = true) := by
    rcases steps (G := Grounded d s) (fun parent bound shape sel no => Grounded.step parent bound shape sel no) ss x0 fold
        part (fun z hz => .inl (start z hz)) q hq with good | len
    · obtain ⟨K, out, _, good⟩ := good tq.rooted
      exact ⟨K, out, good⟩
    · obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
      exact ⟨_, fun _ => rfl, .of_length law len (value_exists F.roots value), fun _ => by simp [Store.ownsValue, value]⟩
  exact ⟨(FormedFit.good_at good tq).1, whole, fun h => out h ▸ (FormedFit.good_at good tq).2⟩

/-! ## The store before the record -/

/-- The event an access falls in is the only one. -/
theorem event_unique (d : RowRun C P Ty) {pre pre' post post' : List (Ev Ty)} {e e' : Ev Ty} {n : Nat}
    (h : d.node.evs = pre ++ e :: post) (h' : d.node.evs = pre' ++ e' :: post')
    (lo : (d.captures pre).accesses ≤ n) (hi : n < (d.captures (pre ++ [e])).accesses)
    (lo' : (d.captures pre').accesses ≤ n) (hi' : n < (d.captures (pre' ++ [e'])).accesses) :
    pre' = pre ∧ e' = e := by
  have before : ∀ {a a' b b' : List (Ev Ty)} {c c' : Ev Ty}, d.node.evs = a ++ c :: b →
      d.node.evs = a' ++ c' :: b' → a'.length < a.length →
      (d.captures (a' ++ [c'])).accesses ≤ (d.captures a).accesses := by
    intro a a' b b' c c' ha ha' lt
    have p : a' ++ [c'] <+: a := List.prefix_of_prefix_length_le (l₃ := d.node.evs)
      ⟨b', by rw [ha']; simp⟩ ⟨c :: b, ha.symm⟩ (by simp; omega)
    obtain ⟨tail, ht⟩ := p
    rw [← ht]
    exact RowShares.accesses_le d (a' ++ [c']) tail
  rcases Nat.lt_trichotomy pre'.length pre.length with lt | eq | gt
  · have := before h h' lt
    omega
  · obtain ⟨hp, ht⟩ := List.append_inj (h'.symm.trans h) eq
    exact ⟨hp, (List.cons.inj ht).1⟩
  · have := before h' h gt
    omega

/-- Every binding record of a name a node binds is its event's. -/
theorem record_event (d : RowInput C P Ty) {name : String} (mem : name ∈ d.node.evs.flatMap Ev.boundRefs)
    (x : RowAccess d.toRowRun) {ts : List Place} {support : RefSupport}
    (record : .refBind (.binding d.f.act name) ts support ∈ x.added) :
    ∃ pre e post i, d.node.evs = pre ++ e :: post ∧ e.boundRefs[i]? = some name ∧
      x.sourceAt pre e i name ts support := by
  rcases d.toRowRun.source_records.2 x _ ts support record with
    atomic | ⟨pre, e, post, i, name', split, slot, hroot, source⟩
  · obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    have only := d.toRowRun.atomic_only (Ev.mem_of_getLast? last)
    rw [only] at mem
    simp [Ev.boundRefs] at mem
  · obtain rfl := (Root.binding.inj hroot).2
    exact ⟨pre, e, post, i, split, slot, source⟩

/-- Every write between capture and installation is to a reference name.
A typed handle head cannot have such a root. This also keeps a caller head
through installation, independently of permission to use it later. -/
theorem position_after_record (d : RowInput C P Ty) {name : String} {T : Ty}
    (mem : name ∈ d.node.evs.flatMap Ev.boundRefs) (decl : d.b.decl? name = some (T, .ref))
    (x : RowAccess d.toRowRun) {ts : List Place} {support : RefSupport} {z : Sel}
    (record : .refBind (.binding d.f.act name) ts support ∈ x.added)
    (picked : recordSel ts support.base = some z) (frozen : z.inFrozen = true) :
    ∃ q k t, EntriesTyped.PositionAt d.R.tc x.after (d.R.rootTy d.st.frames x.after) q k t T z ∧
      (q ∈ support.selectors ∨ ∃ pre e i s p,
        x.sourceAt pre e i name ts support ∧ d.snapshot (d.captures pre).accesses = some s ∧
        e.formedPlace d.context name = some p ∧
        RowEdit.inheritedFrozen s d.f.act (d.captures pre).refs p = true ∧ q ∈ RowEdit.callerPaths s) := by
  obtain ⟨pre, e, post, i, split, slot, source⟩ := record_event d mem x record
  obtain ⟨o, root⟩ : ∃ o, z.storage.root = .frozen o := by
    change z.storage.root.isFrozen = true at frozen
    cases eq : z.storage.root <;> simp [eq, Root.isFrozen] at frozen
    exact ⟨_, rfl⟩
  obtain ⟨s, p, _, snap, place, ty, q, k, t, origin, position⟩ :=
    recorded_position d split slot source picked root
  obtain rfl := (Prod.mk.inj (Option.some.inj (ty.symm.trans decl))).1
  refine ⟨q, k, t, ?_, origin.imp id (fun h => ⟨pre, e, i, s, p, source, snap, place, h⟩)⟩
  obtain ⟨s', prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
  have eq := Option.some.inj (snap.symm.trans (d.toRowRun.position_of_boundary pre s' prior cut).2.2.2.1)
  subst s'
  obtain ⟨_, _, after⟩ := d.toRowRun.boundary_exists (pre ++ [e]) ⟨post, by simp [split]⟩
  obtain ⟨lower, index, _⟩ := RowAccess.sourceAt_parts source
  have within := (List.getElem?_eq_some_iff.mp slot).1
  have kept := (RowBinding.binding_lookups split (List.mem_of_getElem? slot) cut after
    d.toRowRun.source_records).2.2 ((RowEvent.accesses x.prior).length + 1) x.after
      (by omega) (by omega) x.snapshot_after
  have event : e ∈ d.node.evs := by simp [split]
  have types := RowBinding.root_types_kept (d := d) event
    (framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running) kept
  obtain ⟨_, path, _⟩ := cut.2.2
  have roots := (RowEdit.prefix_frozen (RowPrefix.step x.path x.advance)).trans (RowEdit.prefix_frozen path).symm
  refine position.kept_root (.of_roots roots) (kept q.root ?_) (congrFun types q.root)
  intro n hn eq
  have head := position.head
  unfold RowEdit.handleHead at head
  split at head
  · rename_i _ _ _ typed
    obtain ⟨_, addr, _⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨_, someTy⟩ := RowHeldFit.root_typed addr
    rw [eq, RowBinding.binding_untyped (d := d) event hn] at someTy
    cases someTy
  · cases head

/-- An event that does not bind a reference variable of the node leaves the
reference it holds: what it holds after the event it held before. -/
theorem event_keeps (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store}
    {prior later : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (after : d.boundary (pre ++ [e]) u later) {r : String} (mem : r ∈ d.node.evs.flatMap Ev.boundRefs)
    (free : r ∉ e.boundRefs) {held : Held} {ts : List Place}
    (root : u.root? (.binding d.f.act r) = some held) (targets : held.targets = some ts) :
    s.root? (.binding d.f.act r) = some held := by
  have first := (d.toRowRun.position_of_boundary pre s prior cut).2.2.2.1
  have last := (d.toRowRun.position_of_boundary _ u later after).2.2.2.1
  have limit : (d.captures (pre ++ [e])).accesses ≤ (RowEvent.accesses d.events).length := by
    have le := RowShares.accesses_le d.toRowRun (pre ++ [e]) post
    have whole := (d.toRowRun.capturePositions d.node.evs).2.1
    rw [show pre ++ [e] ++ post = d.node.evs by simp [split], whole, ← d.access_count] at le
    exact le
  have back : ∀ k v, k ≤ (d.captures (pre ++ [e])).accesses - (d.captures pre).accesses →
      d.snapshot ((d.captures pre).accesses + k) = some v →
      v.root? (.binding d.f.act r) = some held → s.root? (.binding d.f.act r) = some held := by
    intro k
    induction k with
    | zero =>
      intro v _ snap get
      rw [Nat.add_zero, first] at snap
      rw [Option.some.inj snap]
      exact get
    | succ k ih =>
      intro v le snap get
      obtain ⟨x, index⟩ := d.toRowRun.access_at ((d.captures pre).accesses + k) (by omega)
      have next := x.snapshot_after
      rw [index, Nat.add_assoc, snap] at next
      obtain rfl := Option.some.inj next
      have here : d.snapshot ((d.captures pre).accesses + k) = some x.before := by
        rw [← index]
        exact x.path.storeBefore
      have claims : ∀ a value, RowEvent.access a value ∈ x.added → a.claim = true →
          (value.bind Held.targets).isNone = true := by
        exact fun a value inside => d.claims a value (x.made inside)
      rcases x.advance.reference_origin claims get targets with before | bind
      · exact ih x.before (by omega) here before
      · exfalso
        obtain ⟨pre', e', post', i, split', slot, source⟩ := record_event d mem x bind
        obtain ⟨lower, position, _⟩ := RowAccess.sourceAt_parts source
        have within : i < e'.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
        obtain ⟨_, rfl⟩ := event_unique d.toRowRun split split' (n := (RowEvent.accesses x.prior).length)
          (by omega) (by omega) (by omega) (by omega)
        exact free (List.mem_of_getElem? slot)
  have le := RowShares.accesses_le d.toRowRun pre [e]
  exact back ((d.captures (pre ++ [e])).accesses - (d.captures pre).accesses) u (Nat.le_refl _)
    (by rw [Nat.add_sub_cancel' le]; exact last) root

/-- At an event boundary a reference variable an earlier event of the node
bound holds the key sets of its newest capture. -/
theorem captured_selectors (d : RowInput C P Ty) : ∀ (n : Nat) (pre : List (Ev Ty)), pre.length = n →
    ∀ {s : Store} {prior : List RowEvent}, d.boundary pre s prior → ∀ {r : String} {b : RefCapture Ty},
      (d.captures pre).rev.find? (·.name == r) = some b → ∀ {held : Held} {ts : List Place},
      s.root? (.binding d.f.act r) = some held → held.targets = some ts → held.selectors = b.selectors := by
  intro n
  induction n with
  | zero =>
    intro pre len s prior _ r b found
    rw [List.length_eq_zero_iff.mp len] at found
    simp [RowRun.captures, capturesThrough] at found
  | succ n ih =>
    intro pre len s prior cut r b found held ts root targets
    obtain ⟨before, e, rfl⟩ : ∃ before e, pre = before ++ [e] := by
      rcases List.eq_nil_or_concat pre with rfl | ⟨before, e, rfl⟩
      · simp at len
      · exact ⟨before, e, by simp⟩
    obtain ⟨post, whole⟩ := cut.1
    have split : d.node.evs = before ++ e :: post := by rw [← whole]; simp
    obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists before ⟨e :: post, split.symm⟩
    have snap := (d.toRowRun.position_of_boundary before s0 prior0 cut0).2.2.2.1
    have named : r ∈ (before ++ [e]).flatMap Ev.boundRefs := by
      have names := nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input (before ++ [e])
      have eq : b.name = r := by simpa using List.find?_some found
      rw [← names, ← eq]
      refine List.mem_map_of_mem ?_
      simp only [nodeCaptures, List.mem_reverse]
      exact List.mem_of_find?_eq_some found
    have mem : r ∈ d.node.evs.flatMap Ev.boundRefs := by
      rw [← whole, List.flatMap_append]
      exact List.mem_append_left _ named
    rw [StateLanding.captures_snoc] at found
    rcases StateLanding.event_found _ _ _ _ _ _ found with ⟨bound, _, sels, _⟩ | ⟨free, earlier⟩
    · obtain ⟨sel, _, _, now⟩ :=
        (RowBinding.binding_lookups split bound cut0 cut d.toRowRun.source_records).2.1 r bound
      rw [root] at now
      rw [Option.some.inj now, sels, snap]
      cases sel <;> rfl
    · exact ih before (by simpa using len) cut0 earlier
        (event_keeps d split cut0 cut mem free root targets) targets

omit [DecidableEq Ty] in
/-- The set an entries formation reads its keys from is held where it reads
them [PRE-1]. -/
theorem selecting_held {c : Ctx Ty} {val : Valuation} {act : ActId} {cs : CaptureState Ty} {now : Store}
    {y : String} {m keys : RPlace Ty} {i : Sym} {name : String} {data : Store × Sel × List (Nat × Place)}
    {q : Place} (capture : captureSelection c val act cs (some now) (.formEntries y m keys i) name = some data)
    (set : resolveFormation c val now act cs.refs keys = some (.one q)) :
    selectorBacked (now.get? q) = true := by
  unfold captureSelection at capture
  obtain ⟨now', eq, capture⟩ := Option.bind_eq_some_iff.mp capture
  obtain rfl := Option.some.inj eq
  obtain ⟨p, _, capture⟩ := Option.bind_eq_some_iff.mp capture
  obtain ⟨sel, _, capture⟩ := Option.bind_eq_some_iff.mp capture
  obtain ⟨reads, checked, _⟩ := Option.bind_eq_some_iff.mp capture
  unfold formationReads at checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  cases hg : now.get? q with
  | none => simp [set, hg] at checked
  | some held =>
    cases held with
    | owned v =>
      cases ho : Prelude.KeySet.ofOwned v with
      | none => simp [set, hg, ho] at checked
      | some _ =>
        unfold Prelude.KeySet.ofOwned at ho
        split at ho
        · rfl
        · contradiction
    | ref => simp [set, hg] at checked
    | range => simp [set, hg] at checked

/-! ## The parameters a place names -/

/-- A slot path rooted at a reference parameter's target names a parameter. -/
theorem slot_param {d : RowInput C P Ty} {p : RPlace Ty} (slot : slotRootTyped d.b p = true) {z : String}
    (root : p.root = .refParam z) : ∃ x ∈ d.b.params, x.1 = z := by
  simp only [slotRootTyped, root, Bool.and_eq_true, beq_iff_eq] at slot
  obtain ⟨x, found, _⟩ := Option.map_eq_some_iff.mp slot.2
  exact ⟨x, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- A selecting set read below a reference parameter's target is under an
entry of the row, and a row's entries name parameters [EFF-1, EFF-2]. -/
theorem keys_param {d : RowInput C P Ty} {pre post : List (Ev Ty)} {y : String} {m keys : RPlace Ty} {i : Sym}
    (events : d.node.evs = pre ++ .formEntries y m keys i :: post) {z : String}
    (root : keys.root = .refParam z) : ∃ x ∈ d.b.params, x.1 = z := by
  have under := d.toRowRun.accessesUnderRow d.reached.1.2.2.2.2.2.1
  have mem : (⟨.read, resolve (d.captures pre).input keys, false, some keys, none⟩ : SAccess Ty) ∈
      nodeAccesses d.widths d.context d.input d.node.evs := by
    obtain ⟨_, _, _, splitAt⟩ := d.capturePositions pre
    rw [events, splitAt]
    refine List.mem_append_right _ ?_
    simp [nodeAccessesFrom, evAccesses]
  have here := List.all_eq_true.mp (List.all_eq_true.mp under _ mem)
  have direct : Loc.path keys ∈ resolve (d.captures pre).input keys := by
    unfold resolve
    simp [root]
  have ok := here _ direct
  have hr : (Loc.path keys).root = .refParam z := root
  obtain ⟨entry, he, named⟩ : ∃ entry ∈ d.b.row, entry.path.param = z := by
    rcases underRow_param ok hr with ⟨entry, he, covers⟩ | ⟨_, _, _, entry, he, covers⟩
    all_goals
      simp only [entryCovers, Bool.and_eq_true, beq_iff_eq] at covers
      exact ⟨entry, he, covers.1.1.1⟩
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b (List.mem_of_getElem? d.body)) entry he
  obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  exact ⟨x, hx, eq.1.trans named⟩

/-- The handle a checked place crosses is held where it is crossed, outside
every reference variable. -/
theorem crossed_held (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    {name : String} {p : RPlace Ty} {sel : Sel} (cut : d.boundary pre s prior)
    (source : name ∈ d.node.evs.flatMap Ev.boundRefs)
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel) {q : Place}
    (cross : q ∈ crossedHandle d.R.tc d.b (d.R.val d.m d.f) s s d.f.act (d.captures pre).refs p) :
    selectorBacked (s.get? q) = true ∧
      ∀ y t, d.b.decl? y = some (t, .ref) → q.root ≠ .binding d.f.act y := by
  obtain ⟨nf, ⟨o, get⟩, t, typed, _⟩ := FrozenBindings.crossed_typed (c := d.context) (entry := d.m.store)
    (RowBinding.fresh_suffix fresh)
    (fun n root => d.toRowRun.entry_root_agrees cut source (RowBinding.refParam_present resolved root)) fresh cross
  refine ⟨by rw [get]; rfl, fun y u decl eq => ?_⟩
  rw [RowEdit.address_root (d.typesIn_of nf)] at typed
  obtain ⟨T, hT⟩ := root_typed typed
  rw [eq] at hT
  rw [own_of_typed d hT] at decl
  cases decl

/-- The key sets the record of a formation names are held at the boundary
before its event. -/
theorem captured_held (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} {name : String} {p : RPlace Ty} {sel : Sel} {reads : List (Nat × Place)}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) (entryKeys : EntryKeySetsHeld d s)
    (selected : BoundarySelected d pre s prior) (bound : name ∈ e.boundRefs)
    (place : e.formedPlace d.context name = some p)
    (capture : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name =
      some (s, sel, reads))
    (nd : .deref ∉ (writtenSteps d.context p).2) {q : Place}
    (hq : q ∈ captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name) :
    selectorBacked (s.get? q) = true ∧
      ∀ y t, d.b.decl? y = some (t, .ref) → q.root ≠ .binding d.f.act y := by
  have clean := RowBinding.event_clean (d := d) split
  have he : e ∈ d.node.evs := by simp [split]
  have of {held : Held} (known : KeySetsHeld d s held) {z : Place} (hz : z ∈ held.selectors) :
      selectorBacked (s.get? z) = true ∧
        ∀ y t, d.b.decl? y = some (t, .ref) → z.root ≠ .binding d.f.act y :=
    ⟨Anchors.backed_of known.1 hz, known.2 z hz⟩
  have through {p' : RPlace Ty} (nd' : .deref ∉ (writtenSteps d.context p').2)
      (valid : ∀ r, holderOf d.context p' = some r →
        ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧ g.invalid = none)
      (param : ∀ z, p'.root = .refParam z → ∃ x ∈ d.b.params, x.1 = z)
      (inh : q ∈ pathSelectors s d.f.act
        (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p') :
      selectorBacked (s.get? q) = true ∧
        ∀ y t, d.b.decl? y = some (t, .ref) → q.root ≠ .binding d.f.act y := by
    rcases StateLanding.pathSel_cases nd' inh with ⟨r, hr, source⟩ | ⟨z, from_, held, root, mem⟩
    · obtain ⟨g, found, ok⟩ := valid r hr
      have named : g.name = r := by simpa using List.find?_some found
      obtain ⟨w, chosen, known, _⟩ := selected g (List.mem_of_find?_eq_some found) ok
      have root := chosen.root
      rw [named] at root
      apply of known
      rcases source with ⟨keys, newest, mem⟩ | ⟨_, held, root', mem⟩
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp newest
        rw [captured_selectors d _ pre rfl cut hb root chosen.places]
        exact mem
      · rw [root] at root'
        rw [Option.some.inj root']
        exact mem
    · obtain ⟨x, hx, rfl⟩ := param z from_
      exact of (entryKeys.keys x hx held root) mem
  have source : name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  rcases StateLanding.captureSelectors_cases place hq with (inh | cross) | ⟨y, m, keys, i, _, rfl, set, (inh | cross) | rfl⟩
  · exact through nd (fun r hr => StateLanding.formation_valid clean place hr) (fun z root => by
      obtain ⟨p0, slot, same⟩ := OuterEntry.formed_root d he bound place
      exact slot_param slot (same.trans root)) inh
  · obtain ⟨p', _, _, place', capture', _, _, _, fresh, _⟩ :=
      d.toRowRun.formation_checked split cut name bound
    obtain rfl := Option.some.inj (place'.symm.trans place)
    obtain ⟨_, p'', place'', resolved⟩ := StateLanding.captureSelection_parts capture'
    obtain rfl := Option.some.inj (place''.symm.trans place)
    exact crossed_held d cut source resolved fresh cross
  · refine through ?_ (fun r hr => StateLanding.entries_valid clean hr)
      (fun z root => keys_param split root) inh
    have formed := (StateLanding.event_formed d.toRowRun he).1
    simp only [Ev.referentFormed, Bool.and_eq_true, Bool.not_eq_true'] at formed
    intro mem
    have yes := List.contains_iff_mem.mpr mem
    rw [formed.2] at yes
    cases yes
  · obtain ⟨_, _, _, fresh, _⟩ := d.toRowRun.keys_checked split cut set
    exact crossed_held d cut source set fresh cross
  · refine ⟨selecting_held capture set, fun z t decl eq => ?_⟩
    obtain ⟨tk, _, _, _, typed⟩ := d.toRowRun.keys_checked split cut set
    simp only [RowEdit.selectionTyped, beq_iff_eq] at typed
    obtain ⟨T, hT⟩ := root_typed typed
    rw [eq, d.typesIn_of rfl] at hT
    rw [own_of_typed d hT] at decl
    cases decl

/-- Each place a formation selects in a frozen value is in an object the
entry's caller keeps, or reached from a handle its record names: the one the
place crosses, or one the reference it starts from stands on [SHARE-1]. -/
theorem place_anchored (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    {name : String} {p : RPlace Ty} {sel : Sel} (cut : d.boundary pre s prior)
    (entryKeys : EntryKeySetsHeld d s) (selected : BoundarySelected d pre s prior)
    (source : name ∈ d.node.evs.flatMap Ev.boundRefs)
    (valid : ∀ r, holderOf d.context p = some r →
      ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧ g.invalid = none)
    (param : ∀ z, p.root = .refParam z → ∃ x ∈ d.b.params, x.1 = z)
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel)
    (nd : .deref ∉ (writtenSteps d.context p).2) {w : Place}
    (hw : w ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some w) (inside : w.root.isFrozen = true) :
    (∃ o, w.root = .frozen o ∧ d.R.lent o = true) ∨
    ∃ q, (q ∈ pathSelectors s d.f.act (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p ∨
        q ∈ crossedHandle d.R.tc d.b (d.R.val d.m d.f) s s d.f.act (d.captures pre).refs p) ∧
      q.root.isFrozen = false ∧ (∃ o, s.get? q = some (.owned (.handle o))) ∧ EnteredFrom s q w := by
  have wf := RowBinding.boundary_ranges cut
  -- the start's record, where a reference variable is the start
  have holds : ∀ r, holderOf d.context p = some r → ∃ held z, s.root? (.binding d.f.act r) = some held ∧
      held.sel? = some z ∧ KeySetsHeld d s held ∧
      (∀ y, (d.captures pre).refs.lookup r = some y → y = some z) ∧
      ∀ q ∈ held.selectors,
        q ∈ pathSelectors s d.f.act (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p := by
    intro r hr
    obtain ⟨g, found, ok⟩ := valid r hr
    have named : g.name = r := by simpa using List.find?_some found
    obtain ⟨v, chosen, known, _⟩ := selected g (List.mem_of_find?_eq_some found) ok
    have root := chosen.root
    rw [named] at root
    obtain ⟨z, hz⟩ := held_selection chosen.places
    have look := RowBinding.bound_lookup cut (name := r) (sel := z) (by rw [root]; exact hz)
    rw [d.toRowRun.written_lookup cut source] at look
    refine ⟨v.held, z, root, hz, known, ?_, fun q hq => ?_⟩
    · intro y e
      rcases look with none | some
      · rw [none] at e
        cases e
      · exact Option.some.inj (e.symm.trans some)
    · obtain ⟨steps, rfl, _⟩ := RowBinding.holder_shape hr
      show q ∈ (match ((d.captures pre).rev.find? (·.name == r)).map (·.selectors) with
        | some keys => keys
        | none => ((s.root? (.binding d.f.act r)).map Held.selectors).getD [])
      cases newest : (d.captures pre).rev.find? (·.name == r) with
      | none =>
        rw [root]
        exact hq
      | some b =>
        rw [captured_selectors d _ pre rfl cut newest root chosen.places] at hq
        exact hq
  have starts : ∀ z, RowOperands.startSel d.context s d.f.act (d.captures pre).refs p = some z →
      SibsO (some z) ∧ (z.inFrozen = true → ∃ held, (∃ r, s.root? r = some held) ∧ held.sel? = some z ∧
        KeySetsHeld d s held ∧ ∀ q ∈ held.selectors, q ∈ pathSelectors s d.f.act
          (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p) := by
    intro z start
    unfold RowOperands.startSel at start
    cases hh : holderOf d.context p with
    | some r =>
      obtain ⟨held, x, root, hx, known, look, sub⟩ := holds r hh
      obtain rfl : x = z := by
        rw [hh] at start
        dsimp only at start
        cases e : (d.captures pre).refs.lookup r with
        | none =>
          rw [e, root] at start
          exact Option.some.inj (hx.symm.trans start)
        | some y =>
          rw [e] at start
          exact Option.some.inj ((look y e).symm.trans start)
      have eq : held = x.capture held.selectors := by
        cases held <;> simp [Held.sel?] at hx <;> subst hx <;> rfl
      exact ⟨RowBinding.stored_sibs wf (by rw [← eq]; exact root), fun _ => ⟨held, ⟨_, root⟩, hx, known, sub⟩⟩
    | none =>
      rw [hh] at start
      dsimp only at start
      refine ⟨start ▸ (ov_root_sibs (act := d.f.act) wf p.root).1, fun frozen => ?_⟩
      cases hr : p.root with
      | refParam n =>
        rw [hr] at start
        obtain ⟨x, hx, rfl⟩ := param n hr
        cases stored : s.root? (.binding d.f.act (entryName x.1)) with
        | none => simp [rootSel, stored] at start
        | some held =>
          refine ⟨held, ⟨_, stored⟩, ?_, entryKeys.keys x hx held stored, fun q hq => ?_⟩
          · cases held <;> simp [rootSel, stored, Held.sel?] at start ⊢ <;> exact start
          · unfold pathSelectors
            rw [hr]
            simp only [stored, Option.map_some, Option.getD_some]
            exact hq
      | binding n =>
        rw [hr] at start
        cases (show some (Sel.one (Place.binding d.f.act n)) = some z from start)
        cases frozen
      | constant n =>
        rw [hr] at start
        cases (show some (Sel.one ⟨.constant n, []⟩) = some z from start)
        cases frozen
      | state n =>
        rw [hr] at start
        simp only [rootSel] at start
        split at start
        · cases start
          cases frozen
        · cases start
  rcases FrozenBindings.formed_reached (c := d.context) nd (fun z start => (starts z start).1) resolved hw
    inside with ⟨q, cross, rest⟩ | ⟨z, start, frozen, below⟩
  · exact .inr ⟨q, .inr cross, rest⟩
  · obtain ⟨held, ⟨_, stored⟩, hz, known, sub⟩ := (starts z start).2 frozen
    exact (FrozenBindings.anchored_reaches entryKeys.closed wf (Anchors.live_iff.mp known.1).2 hz stored frozen
      below).imp id fun ⟨q, hq, rest⟩ => ⟨q, .inl (sub q hq), rest⟩

/-- The record of a formation names a handle for each frozen value it names a
place of, but those the entry's caller keeps. -/
theorem captured_anchored (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} {name : String} {p : RPlace Ty} {sel : Sel} {reads : List (Nat × Place)}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) (entryKeys : EntryKeySetsHeld d s)
    (selected : BoundarySelected d pre s prior) (bound : name ∈ e.boundRefs)
    (place : e.formedPlace d.context name = some p)
    (capture : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name =
      some (s, sel, reads)) {held : Held} (hs : held.sel? = some sel)
    (keys : held.selectors = captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name) :
    held.anchored d.R.lent s = true := by
  have clean := RowBinding.event_clean (d := d) split
  have he : e ∈ d.node.evs := by simp [split]
  have source : name ∈ d.node.evs.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e, he, bound⟩
  obtain ⟨p', sel', _, place', capture', _, _, _, fresh, _⟩ :=
    d.toRowRun.formation_checked split cut name bound
  obtain rfl : p = p' := Option.some.inj (place.symm.trans place')
  obtain rfl : sel = sel' := congrArg (fun y : Store × Sel × List (Nat × Place) => y.2.1)
    (Option.some.inj (capture.symm.trans capture'))
  obtain ⟨_, p'', place'', resolved⟩ := StateLanding.captureSelection_parts capture'
  obtain rfl : p = p'' := Option.some.inj (place.symm.trans place'')
  have main {w : Place} := place_anchored d cut entryKeys selected source
    (fun r hr => StateLanding.formation_valid clean place hr) (fun z root => by
      obtain ⟨p0, slot, same⟩ := OuterEntry.formed_root d he bound place
      exact slot_param slot (same.trans root)) resolved (RowBinding.fresh_suffix fresh) (w := w)
  refine Anchors.anchored_iff.mpr fun z hz inside => ?_
  rcases List.mem_append.mp hz with named | sel'
  · have hw : z ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some z := by
      rcases List.mem_append.mp named with target | base
      · exact .inl (by rw [(held_parts hs).1] at target; exact target)
      · refine .inr ?_
        cases held <;> simp [Held.sel?] at hs <;> subst hs
        · cases base
        · exact congrArg some (List.mem_singleton.mp base).symm
    exact (main hw inside).imp id fun ⟨q, from_, rest⟩ =>
      ⟨q, by rw [keys]; exact StateLanding.captureSelectors_supports place capture from_, rest⟩
  · -- a selector in a frozen value is the reference's own key set or one its start stands on
    rw [keys] at sel'
    have through {p1 : RPlace Ty} (nd1 : .deref ∉ (writtenSteps d.context p1).2)
        (valid : ∀ r, holderOf d.context p1 = some r →
          ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧ g.invalid = none)
        (param : ∀ z, p1.root = .refParam z → ∃ x ∈ d.b.params, x.1 = z)
        (inh : z ∈ pathSelectors s d.f.act
          (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p1) :
        (∃ o, z.root = .frozen o ∧ d.R.lent o = true) ∨ ∃ q ∈ pathSelectors s d.f.act
            (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p1,
          q.root.isFrozen = false ∧ (∃ o, s.get? q = some (.owned (.handle o))) ∧ EnteredFrom s q z := by
      have of {held : Held} (known : KeySetsHeld d s held) (mem : z ∈ held.selectors) :=
        Anchors.anchored_iff.mp (Anchors.live_iff.mp known.1).2 z (List.mem_append_right _ mem) inside
      cases hh : holderOf d.context p1 with
      | some r =>
        obtain ⟨steps, rfl, _⟩ := RowBinding.holder_shape hh
        obtain ⟨g, found, ok⟩ := valid r hh
        have named : g.name = r := by simpa using List.find?_some found
        obtain ⟨v, chosen, known, _⟩ := selected g (List.mem_of_find?_eq_some found) ok
        have root := chosen.root
        rw [named] at root
        have same : pathSelectors s d.f.act
            (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors))
            (⟨.binding r, .deref :: steps⟩ : RPlace Ty) = v.held.selectors := by
          show (match ((d.captures pre).rev.find? (·.name == r)).map (·.selectors) with
            | some keys => keys
            | none => ((s.root? (.binding d.f.act r)).map Held.selectors).getD []) = _
          cases newest : (d.captures pre).rev.find? (·.name == r) with
          | none => rw [root]; rfl
          | some b => exact (captured_selectors d _ pre rfl cut newest root chosen.places).symm
        rw [same] at inh ⊢
        exact of known inh
      | none =>
        rcases StateLanding.pathSel_cases nd1 inh with ⟨r, hr, _⟩ | ⟨n, from_, held, root, mem⟩
        · rw [hh] at hr
          cases hr
        · obtain ⟨x, hx, rfl⟩ := param n from_
          have same : pathSelectors s d.f.act
              (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p1 = held.selectors := by
            unfold pathSelectors
            rw [from_]
            simp only [root, Option.map_some, Option.getD_some]
          rw [same]
          exact of (entryKeys.keys x hx held root) mem
    have noCross {p1 : RPlace Ty} (cross : z ∈ crossedHandle d.context.tc d.context.body (d.R.val d.m d.f) s s
        d.f.act (d.captures pre).refs p1) : False := by
      rw [FrozenBindings.crossed_outside cross] at inside
      cases inside
    rcases StateLanding.captureSelectors_cases place sel' with (inh | cross) |
      ⟨y, m, ks, i, set0, rfl, set, below⟩
    · exact (through (RowBinding.fresh_suffix fresh)
        (fun r hr => StateLanding.formation_valid clean place hr) (fun z root => by
          obtain ⟨p0, slot, same⟩ := OuterEntry.formed_root d he bound place
          exact slot_param slot (same.trans root)) inh).imp id fun ⟨q, from_, rest⟩ =>
        ⟨q, by rw [keys]; exact StateLanding.captureSelectors_supports place capture (.inl from_), rest⟩
    · exact (noCross cross).elim
    · obtain ⟨_, _, _, freshK, _⟩ := d.toRowRun.keys_checked split cut set
      have from_ : (∃ o, z.root = .frozen o ∧ d.R.lent o = true) ∨ ∃ q, (q ∈ pathSelectors s d.f.act
            (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) ks ∨
          q ∈ crossedHandle d.R.tc d.b (d.R.val d.m d.f) s s d.f.act (d.captures pre).refs ks) ∧
          q.root.isFrozen = false ∧ (∃ o, s.get? q = some (.owned (.handle o))) ∧ EnteredFrom s q z := by
        rcases below with (inh | cross) | rfl
        · exact (through (RowBinding.fresh_suffix freshK)
            (fun r hr => StateLanding.entries_valid clean hr) (fun z root => keys_param split root) inh).imp id
            fun ⟨q, from_, rest⟩ => ⟨q, .inl from_, rest⟩
        · exact (noCross cross).elim
        · exact place_anchored d cut entryKeys selected source
            (fun r hr => StateLanding.entries_valid clean hr) (fun z root => keys_param split root) set
            (RowBinding.fresh_suffix freshK)
            (.inl (List.mem_singleton_self _)) inside
      exact from_.imp id fun ⟨q, from_, rest⟩ =>
        ⟨q, by rw [keys]; exact StateLanding.captureSelectors_keys place set (.inl from_), rest⟩

/-- What a formation selects in a frozen object's value exists and fits the
type it is selected at: the value has the type its object was created at. -/
theorem frozen_present (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} {name : String} {p : RPlace Ty} {sel : Sel} {v : Ty}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) (F : Before d pre s)
    (selected : BoundarySelected d pre s prior) (bound : name ∈ e.boundRefs)
    (place : e.formedPlace d.context name = some p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (boundSoFar d.f.act prior) p = some sel) {q : Place} (hq : q ∈ sel.places) (inside : q.root.isFrozen = true)
    (typed : PlaceAt d.R.tc s (d.typesIn s (d.captures pre) p) v q) :
    s.placeExists q = true ∧ holdsFitExcept d.R.tc s v q [] = true := by
  have law := RowEditAccess.lawful d
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨ready, noPart⟩ := RowOccupied.formed_ready (RowBinding.event_clean (d := d) split) bound place
  have formed : evTyped d.context.tc d.R.prog d.fn d.context.body e = true :=
    (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  obtain ⟨p0, sameRoot, slot⟩ := RowOccupied.formed_root_typed (c := d.context) formed place
  have slot' : slotRootTyped d.b p0 = true := slot
  have noState : ∀ x, p.root ≠ .state x := by
    intro x eq
    simp [slotRootTyped, sameRoot.trans eq] at slot'
  obtain ⟨o, root⟩ : ∃ o, q.root = .frozen o := by
    cases hr : q.root <;> simp [hr, Root.isFrozen] at inside
    exact ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := typed.rooted
  rw [root] at hT
  obtain ⟨_, path, _⟩ := cut.2.2
  obtain ⟨w, value, fit⟩ := (d.contents path).of_reachTy _ o T hT
  have good : ∀ z : Place, z.root = .frozen o → s.placeExists z = true → s.holds z = true →
      FormedFit.Good d.R.tc s (d.typesIn s (d.captures pre) p) [] z := fun z hz there held =>
    .within law hT value fit hz there held
  have whole : s.get? ⟨.frozen o, []⟩ = some (.owned w) := by simpa [Store.get?] using value
  obtain ⟨ss, x0, part, fold, origin, _⟩ := start d (fun _ _ => RowBinding.bound_lookup cut)
    (fun g gm valid => by
      obtain ⟨w, chosen, _⟩ := selected g gm valid
      obtain ⟨x, hx⟩ := held_selection chosen.places
      exact ⟨x, by rw [chosen.root]; exact hx⟩) ready noPart noState fresh
  have begin0 : ∀ z ∈ x0.places, z.root = .frozen o → True ∧
      FormedFit.Good d.R.tc s (d.typesIn s (d.captures pre) p) [] z := by
    intro z hz hr
    refine ⟨trivial, ?_⟩
    rcases origin with ⟨m, root', hs⟩ | ⟨m, _, _, rfl⟩ | ⟨c, _, rfl⟩ | ⟨g, gm, valid, _, hx⟩
    · obtain ⟨_, fl, _⟩ := entry_at F (entry_mem hs slot' (sameRoot.trans root') hz)
      obtain ⟨u, hu⟩ := EntriesTyped.occupied fl
      exact good z hr (value_exists F.roots hu) (by simp [Store.holds, hu])
    · rw [List.mem_singleton.mp hz] at hr
      cases hr
    · rw [List.mem_singleton.mp hz] at hr
      cases hr
    · obtain ⟨w, chosen, _, _, fits⟩ := selected g gm valid
      have hx : w.held.sel? = some x0 := by simpa [chosen.root] using hx
      have targets : w.targets = x0.places := Option.some.inj (chosen.places.symm.trans (held_parts hx).1)
      have capture : w.held = x0.capture w.held.selectors := by
        generalize w.held = held at hx
        cases held <;> simp [Held.sel?] at hx <;> subst hx <;> rfl
      have sibs := RowBinding.stored_sibs (ks := w.held.selectors) (RowBinding.boundary_ranges cut)
        (by rw [← capture]; exact chosen.root)
      have into : w.held.intoFrozen = true := by
        have side : w.held.intoFrozen = x0.inFrozen := by
          rw [capture]
          cases x0 <;> rfl
        rw [side, ← ov_place_frozen sibs hz, hr]
        rfl
      have fitw := fits into
      unfold heldFits at fitw
      split at fitw
      rotate_left
      · cases fitw
      simp only [hx, Bool.and_eq_true] at fitw
      obtain ⟨_, _, each⟩ := selFits_iff.mp fitw.1
      exact good z hr (List.all_eq_true.mp chosen.existsAt z (by rw [targets]; exact hz))
        (holds_of_fit (each z hz) (by simp [exemptUnder]))
  have there : RowEdit.lengthPlace d.R.tc s (d.typesIn s (d.captures pre) p) q = true →
      FormedFit.Good d.R.tc s (d.typesIn s (d.captures pre) p) [] q := by
    intro len
    obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
    exact .of_length law len (value_exists F.roots value)
  exact good_at ((FormedFit.walk (F := fun z => z.root = .frozen o) (R := True) law (fun _ _ h => h)
    (fun o' h => by
      obtain rfl : o' = o := Root.frozen.inj h
      exact ⟨trivial, good _ rfl (value_exists F.roots whole) (by simp [Store.holds, whole])⟩)
    (fun _ _ _ _ _ _ _ ex => by simp [exemptUnder] at ex) ss x0 fold part begin0 q hq root).elim (·.2) there) typed

/-- At an access of an event before which the boundary is shaped and its
valid references selected, the places a source binding's record selects exist
in the store before the access, its key sets are held and lie outside the
variable's own binding, and outside the activation the places fit but at the reached entry
targets and the open statement's state, and in a frozen value with no hole. -/
theorem formed_present (d : RowInput C P Ty)
    {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (shaped : BoundaryShaped d pre s) (entryKeys : EntryKeySetsHeld d s) (selected : BoundarySelected d pre s prior)
    (occupied : RowOccupied.BoundaryOccupied d pre s) (x : RowAccess d.toRowRun) (lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length)
    (hi : (RowEvent.accesses x.prior).length < (d.captures (pre ++ [e])).accesses)
    {name : String} {ts : List Place} {support : RefSupport} {held : Held}
    (mem : name ∈ d.node.evs.flatMap Ev.boundRefs)
    (record : .refBind (.binding d.f.act name) ts support ∈ x.added)
    (ht : held.targets = some ts) (hb : held.support = support) :
    d.node.beginsAtomic = false ∧ ts.all x.before.borrowedThere = true ∧
      (∀ q ∈ support.selectors, q.root ≠ .binding d.f.act name) ∧ KeySetsHeld d x.before held ∧
      (ts.all (outsideAct d.f.act) = true →
        heldFits d.R.lent d.R.tc x.before (rowEntryTargets d.m.store d.b d.f.act d.j) d.b name held = true) ∧
      (held.intoFrozen = true → heldFits d.R.lent d.R.tc x.before [] d.b name held = true) := by
  obtain ⟨pre', e', post', i, split', slot, source⟩ := record_event d mem x record
  unfold RowAccess.sourceAt at source
  obtain ⟨lower, index, _, s', sel, reads, snap, capture, pick, keys⟩ := source
  have within : i < e'.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
  obtain ⟨rfl, rfl⟩ := event_unique d.toRowRun split split' lo hi (by omega) (by omega)
  have bound : name ∈ e'.boundRefs := List.mem_of_getElem? slot
  have at0 : d.snapshot (d.captures pre').accesses = some s :=
    (d.toRowRun.position_of_boundary pre' s prior cut).2.2.2.1
  obtain rfl : s' = s := Option.some.inj (snap.symm.trans at0)
  have F := before_of d split cut bound shaped
  obtain ⟨p, sel', reads', place, capture', _, _, ⟨t, decl, ty⟩, captured, fresh⟩ :=
    (d.toRowRun.formation_checked split cut) name bound
  obtain rfl : sel' = sel := congrArg (fun y : Store × Sel × List (Nat × Place) => y.2.1)
    (Option.some.inj (capture'.symm.trans capture))
  subst hb
  have heldEq : held = sel'.capture held.selectors := RowBinding.record_held ht pick
  have hs : held.sel? = some sel' := by
    rw [heldEq]
    cases sel' <;> rfl
  have tsEq : ts = sel'.places := Option.some.inj (ht.symm.trans (held_parts hs).1)
  obtain ⟨v, hv, addr⟩ := placed_places (placed_of_source ty)
  have good : ∀ q ∈ sel'.places, s'.placeExists q = true ∧ (q.path = [] → s'.ownsValue q = true) ∧
      (outsideAct d.f.act q = true →
        holdsFitExcept d.R.tc s' v q (rowEntryTargets d.m.store d.b d.f.act d.j) = true) ∧
      (q.root.isFrozen = true → holdsFitExcept d.R.tc s' v q [] = true) := by
    intro q hq
    cases nf : q.root.isFrozen with
    | true =>
      obtain ⟨there, fit⟩ := frozen_present d split cut F selected bound place fresh hq nf (addr q hq)
      exact ⟨there, fun _ => owns_of_fit fit (by simp [exemptUnder]),
        fun _ => holdsFit_mono (fun _ h => by simp at h) fit, fun _ => fit⟩
    | false =>
      have source : name ∈ d.node.evs.flatMap Ev.boundRefs := by
        exact List.mem_flatMap.mpr ⟨e', by simp [split], bound⟩
      obtain ⟨_, p', place', resolved⟩ := StateLanding.captureSelection_parts capture'
      obtain rfl := Option.some.inj (place'.symm.trans place)
      have valid := (RowOccupied.formed_ready (RowBinding.event_clean (d := d) split) bound place).1.1
      obtain ⟨_, here⟩ := RowBinding.boundary_fresh cut (fun _ => d.typesIn_of) (fun n hn => by
          obtain ⟨g, found, ok⟩ := valid n hn
          obtain rfl : g.name = n := by simpa using List.find?_some found
          obtain ⟨w, chosen, _⟩ := selected g (List.mem_of_find?_eq_some found) ok
          obtain ⟨x, hx⟩ := held_selection chosen.places
          exact ⟨x, by rw [chosen.root]; exact hx⟩)
        (fun n root => d.toRowRun.entry_root_agrees cut source (RowBinding.refParam_present resolved root))
        fresh hq nf
      obtain ⟨there, whole, fit⟩ := selected_good d split cut F selected occupied bound place here q hq v
        ((addr q hq).imp (fun typed => (RowEdit.address_root (d.typesIn_of nf)).symm.trans typed)
          fun word => ⟨word.1, (RowEdit.wordPos_root (d.typesIn_of nf)).symm.trans word.2⟩)
      exact ⟨there, whole, fit, fun h => by cases h⟩
  obtain ⟨_, _, after⟩ := d.toRowRun.boundary_exists (pre' ++ [e']) ⟨post, by simp [split]⟩
  have he : e' ∈ d.node.evs := by simp [split]
  have kept := (RowBinding.binding_lookups split bound cut after d.toRowRun.source_records).2.2
    (RowEvent.accesses x.prior).length x.before lo (Nat.le_of_lt hi) x.path.storeBefore
  have same : ∀ r, (d.R.rootTy d.st.frames s' r).isSome = true → x.before.root? r = s'.root? r := by
    intro r hr
    apply kept r
    intro n hn eq
    rw [eq, RowBinding.binding_untyped (d := d) he hn] at hr
    simp at hr
  have under : ∀ q ∈ sel'.places, ∀ path, x.before.get? ⟨q.root, path⟩ = s'.get? ⟨q.root, path⟩ := by
    intro q hq path
    cases nf : q.root.isFrozen with
    | true =>
      obtain ⟨o, root⟩ : ∃ o, q.root = .frozen o := by
        cases hr : q.root <;> simp [hr, Root.isFrozen] at nf
        exact ⟨_, rfl⟩
      obtain ⟨_, path0, _⟩ := cut.2.2
      have eq := (RowEdit.prefix_frozen x.path).trans (RowEdit.prefix_frozen path0).symm
      have same := RowEdit.frozen_root eq o
      unfold Store.get?
      rw [root, same]
    | false =>
      obtain ⟨T, hT⟩ := (addr q hq).rooted
      rw [d.typesIn_of nf] at hT
      exact RowBinding.declared_get same (q := ⟨q.root, path⟩) (by simp [hT])
  have sets : ∀ q ∈ held.selectors, selectorBacked (x.before.get? q) = true ∧
      q.root ≠ .binding d.f.act name ∧ ∀ y t, d.b.decl? y = some (t, .ref) → q.root ≠ .binding d.f.act y := by
    intro q hq
    have hq' : q ∈ captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre') (some s') e' name := by
      rw [← keys]
      exact hq
    obtain ⟨backed, apart⟩ := captured_held d split cut entryKeys selected bound place capture
      (RowBinding.fresh_suffix fresh) hq'
    have unbound : ∀ n ∈ e'.boundRefs, q.root ≠ .binding d.f.act n := by
      intro n hn
      obtain ⟨tn, decl⟩ := RowBinding.binding_declared (d := d.toRowRun) he hn
      exact apart n tn decl
    have root := kept q.root unbound
    refine ⟨?_, unbound name bound, apart⟩
    have here : x.before.get? q = s'.get? q := by
      unfold Store.get?
      rw [root]
    rw [here]
    exact backed
  have acts : x.before.acts = s'.acts :=
    (acts_before d.toRowRun x).trans (acts_boundary d.toRowRun cut).symm
  have live : selectorRootsLive d.R.lent x.before held = true := by
    have ⟨_, path0, _⟩ := cut.2.2
    refine Anchors.live_kept (s := s') (fun q hq => ?_)
      (.of_roots ((RowEdit.prefix_frozen x.path).trans (RowEdit.prefix_frozen path0).symm))
      (Anchors.live_iff.mpr ⟨fun q hq => ?_, captured_anchored d split cut entryKeys selected bound place capture hs
        keys⟩)
    · obtain ⟨_, apart⟩ := captured_held d split cut entryKeys selected bound place capture
        (RowBinding.fresh_suffix fresh) (by rw [← keys]; exact hq)
      have root := kept q.root fun n hn => by
        obtain ⟨tn, decl⟩ := RowBinding.binding_declared (d := d.toRowRun) he hn
        exact apart n tn decl
      unfold Store.get?
      rw [root]
    · exact (captured_held d split cut entryKeys selected bound place capture
        (RowBinding.fresh_suffix fresh) (by rw [← keys]; exact hq)).1
  refine ⟨F.noBegin, ?_, fun q hq => (sets q hq).2.1,
    ⟨live, fun q hq => (sets q hq).2.2⟩, fun outs => ?_, fun into => ?_⟩
  · rw [tsEq, List.all_eq_true]
    intro q hq
    obtain ⟨here, whole, _⟩ := good q hq
    refine (PlaceFrame.borrowed_iff _ q).mpr ⟨(exists_same acts (under q hq)).trans here, fun empty => ?_⟩
    have same := under q hq q.path
    show x.before.ownsValue ⟨q.root, q.path⟩ = true
    unfold Store.ownsValue
    rw [same]
    exact whole empty
  · rw [tsEq, List.all_eq_true] at outs
    unfold heldFits
    simp only [decl, hs, Bool.and_eq_true]
    refine ⟨?_, live⟩
    refine selFits_iff.mpr ⟨v, hv, fun q hq => ?_⟩
    rw [holdsFitExcept_same (under q hq q.path)]
    exact (good q hq).2.2.1 (outs q hq)
  · unfold heldFits
    simp only [decl, hs, Bool.and_eq_true]
    refine ⟨?_, live⟩
    refine selFits_iff.mpr ⟨v, hv, fun q hq => ?_⟩
    rw [holdsFitExcept_same (under q hq q.path)]
    obtain ⟨y, eq, inside⟩ := RowBinding.frozen_start into
    obtain rfl : y = sel' := by
      rw [eq] at hs
      cases y <;> exact Option.some.inj hs
    exact (good q hq).2.2.2 ((ov_place_frozen (RowBinding.placed_sibs (placed_of_source ty)) hq).trans inside)

end Row

/-- A place a formation selects exists, a whole root it selects holds an owned value,
and the place fits outside the activation, at each access of an event before which the boundary is shaped and its valid
references selected. -/
theorem rowFormedStepFromInput :
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowInput C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s : Store) (prior : List RowEvent),
    d.node.evs = pre ++ e :: post → d.boundary pre s prior →
    BoundaryShaped d pre s → EntryKeySetsHeld d s → BoundarySelected d pre s prior →
    RowOccupied.BoundaryOccupied d pre s →
    ∀ x : RowAccess d.toRowRun,
      (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length →
      (RowEvent.accesses x.prior).length < (d.captures (pre ++ [e])).accesses →
      RowInput.presentAt d x := by
  intro C P Ty _ _ d pre e post s prior split cut shaped entryKeys selected occupied x lo hi name ts support held mem record ht hb
  obtain ⟨noBegin, present, apart, _, fits, _⟩ := formed_present d split cut shaped entryKeys selected occupied x lo hi mem
    record ht hb
  refine ⟨present, apart, fun outs => heldFits_mono (fun z hz => ?_) (fits (Bool.and_eq_true_iff.mp outs).1)⟩
  unfold selectionHoles
  rw [waiting_none d.toRowRun noBegin]
  have hz' : z ∈ rowHoles d.m.store d.b d.f.act [] ++ d.b.openState d.j d.m.store d.f.act := hz
  rcases List.mem_append.mp hz' with h | h
  · refine List.mem_append_left _ ?_
    unfold rowHoles at h ⊢
    exact List.mem_append_right _ (by simpa using h)
  · exact List.mem_append_right _ h

theorem rowFormedStep : RowFormedStep := by
  intro C P Ty _ _ d
  exact rowFormedStepFromInput C P Ty d.toInput

end RowFormedStep
end Kernel
