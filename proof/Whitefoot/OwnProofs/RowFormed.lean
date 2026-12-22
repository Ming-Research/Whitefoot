import Whitefoot.OwnProofs.RowOccupied
import Whitefoot.OwnProofs.RowLastBinding

/-!
# The shape at event boundaries and existence at a formation (part L4, block D, part 4c)

Whether a place a source binding records exists depends on how many parts
the values along its path have, and an access changes a part count only by
writing a whole value at the place or above it. So the places a formation
selects exist where, at the start of its event, the live own-mode bindings,
the reached entry targets and the open statement's state have their declared
shapes (`BoundaryShaped`), which event typing keeps from event to event
(`srcTyped`), and every valid reference of the event's state has a selection
(`BoundarySelected`, the holder clause of `RowBoundarySelected` with the
boundary's own holes and its key sets).

The statements here speak of one event boundary, so that the boundary
induction can use them at every binding. `RowShapeStep` is proved in
`RowShape.lean`, which also proves `RowShapeStart` from
`OpenStateShapedOnEntry` and `EntryKeySetsHeldOnEntry`, still open; `RowFormedStep` (#1638) is proved in
`RowFormedStep.lean` and `EntryOccupancyKept` (#1636) in `EntryOccupancy.lean`.
`rowFormedPlacesPresent_of_boundaries` checks that `RowFormedStep` and the
boundary clauses give `RowFormedPlacesPresent`.
-/

namespace Kernel

section Boundaries

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a value need not fill at the event boundary `pre`: the destination
the row's control writes later, once the node's events have ended. A call and
an update are their node's last event, and the event reads its operands before
it empties the destination, so before it the destination holds its value
[EXEC-2, OWN-17]. -/
def boundaryHoles (d : RowContext C P Ty) (pre : List (Ev Ty)) : List Place :=
  if pre.length < d.node.evs.length then [] else d.ctl.pendingDest

/-- The key sets a reference of the activation depends on are held in store
`s`, whatever the reference selects, and none lies in a reference variable of
the activation [PRE-1]. A formation through the reference records them again. -/
def KeySetsHeld (d : RowContext C P Ty) (s : Store) (held : Held) : Prop :=
  selectorRootsLive s held = true ∧
  ∀ q ∈ held.selectors, ∀ y t, d.b.decl? y = some (t, .ref) → q.root ≠ .binding d.f.act y

/-- The key sets each reference parameter of the running body was passed with
are held in store `s` [PRE-1]. -/
def EntryKeySetsHeld (d : RowContext C P Ty) (s : Store) : Prop :=
  ∀ p ∈ d.b.params, ∀ held, s.root? (.binding d.f.act (entryName p.1)) = some held → KeySetsHeld d s held

/-- At the event boundary `pre`, in store `s`, apart from the row's pending
destination after the node's last event (`boundaryHoles`): each live own-mode
binding of the state there has its declared shape (`liveFit`), each entry
target the row reaches has its parameter's (`entryTargetsFit`), and the state
of the statement open on entry has the shape of its binding's type
(`holdsFitExcept`) [OWN-17, EFF-1, SHARE-2, WIN-1]. The key sets a reference
parameter was passed with are held too (`EntryKeySetsHeld`) [PRE-1]. These are what a read at
the boundary reaches outside a valid reference's own fit, which
`selectionHoles` exempts at an intermediate cut. -/
def BoundaryShaped (d : RowContext C P Ty) (pre : List (Ev Ty)) (s : Store) : Prop :=
  liveFit d.R.tc s d.b d.f.act (boundaryHoles d pre) (d.captures pre).input = true ∧
  entryTargetsFit d.R.tc s d.b d.f.act (boundaryHoles d pre) = true ∧
  (∀ x t q, d.b.openBinder d.j = some x → d.b.decl? x = some (t, .ref) →
    d.b.openState d.j d.m.store d.f.act = some q →
    holdsFitExcept d.R.tc s t q (boundaryHoles d pre) = true) ∧
  EntryKeySetsHeld d s

/-- What the fit of a selection outside the activation leaves alone at the
event boundary `pre`: the places `selectionHoles` exempts, the row's pending
destination among them only once the node's events have ended
(`boundaryHoles`). Until then no access empties the destination, and a write
outside the activation lies under a reached entry target or in the open
statement's state. -/
def boundarySelectionHoles (d : RowContext C P Ty) (pre : List (Ev Ty)) (name : String) : List Place :=
  rowHoles d.m.store d.b d.f.act (boundaryHoles d pre) ++
    referentHoles (d.ctl.waitingBinder d.node) name (d.b.openState d.j d.m.store d.f.act).toList

/-- At the event boundary `pre`, in store `s` after the records `prior`, each
reference variable the state there holds valid has a selection (`RowSelected`),
which fits outside the activation but at the holes of the boundary
(`boundarySelectionHoles`), and whose key sets are held [REF-1, REF-2, PRE-1].
The first part is the holder clause of `RowBoundarySelected`; after the node's
last event it gives the fit. -/
def BoundarySelected (d : RowContext C P Ty) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent) :
    Prop :=
  ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
    ∃ w, RowSelected d.toRowRun h s prior w ∧ KeySetsHeld d s w.held ∧
      ((w.targets.all (outsideAct d.f.act) && w.held.base.all (outsideAct d.f.act)) = true →
        heldFits d.R.tc s (boundarySelectionHoles d pre h.name) d.b h.name w.held = true)

end Boundaries

/-- The row's first boundary is shaped: the frame's agreement on entry gives
the live bindings' and the reached entry targets' fits (`fitsIn`),
`OpenStateShapedOnEntry` the open statement's state's, and
`EntryKeySetsHeldOnEntry` the arguments' key sets, from which
`RowShape.rowShapeStart_of_openState` proves it. -/
def RowShapeStart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (s : Store) (prior : List RowEvent),
    d.boundary [] s prior → BoundaryShaped d [] s

/-- On entry to a row the state of the statement open there has the shape of
the type its binding declares, every part filled [SHARE-2, WIN-1]. The
frame's agreement tells it only of a binding that is still a valid holder,
and an ending statement's edge can invalidate it. `RowShapeStart` follows
(`RowShape.rowShapeStart_of_openState`). -/
def OpenStateShapedOnEntry : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (x : String) (t : Ty) (q : Place),
    d.b.openBinder d.j = some x → d.b.decl? x = some (t, .ref) →
    d.b.openState d.j d.m.store d.f.act = some q →
    holdsFitExcept d.R.tc d.m.store t q [] = true

/-- On entry to a row the key sets each reference parameter was passed with
are held [PRE-1]. A call checks them when it passes the argument, and
`entryKeysApart` keeps the activation's own writes from them; what keeps them
held while the activation is suspended is the stack's, not this row's.
`RowShapeStart` follows (`RowShape.rowShapeStart_of_openState`). -/
def EntryKeySetsHeldOnEntry : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty), EntryKeySetsHeld d d.m.store

/-- An event keeps the boundary shaped: a value it writes is of its
destination's declared type, since it is the value of a typed source or one
the event reads (`srcTyped`, `evWrites`), and what a read there finds is of
its place's shape, by the boundary's own clauses or a valid reference's
selection [TYPE-5, SET-1, EXEC-2, OWN-17]. A place the event writes under is
no vacant slot by the boundary's occupancy (`BoundaryOccupied`)
[WIN-1]. `RowShape.rowShapeStep` proves it. -/
def RowShapeStep : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s s' : Store) (prior prior' : List RowEvent),
    d.node.evs = pre ++ e :: post → d.boundary pre s prior → d.boundary (pre ++ [e]) s' prior' →
    BoundaryShaped d pre s → BoundarySelected d pre s prior → RowOccupied.BoundaryOccupied d pre s →
    BoundaryShaped d (pre ++ [e]) s'

/-- Where the boundary before an event is shaped and its valid references
selected, `RowFormedPlacesPresent`'s conclusion holds at each access of the
event (`FormedPlacesPresentAt`): a place a formation selects exists, from the
fit and typed path of what it starts at, and fits outside the activation
[REF-1, REF-4, OP-4, WIN-1]. `RowFormedStep.rowFormedStep` proves it. -/
def RowFormedStep : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s : Store) (prior : List RowEvent),
    d.node.evs = pre ++ e :: post → d.boundary pre s prior →
    BoundaryShaped d pre s → BoundarySelected d pre s prior →
    ∀ x : RowAccess d.toRowRun,
      (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length →
      (RowEvent.accesses x.prior).length < (d.captures (pre ++ [e])).accesses →
      FormedPlacesPresentAt d x

/-- At each event boundary, each place of `rowEntryTargets` outside the
activation that is among its storage's filled slots in the store the row
starts from still is [WIN-1, EFF-5]: the entry-window clause of
`RowBoundarySelected`. A slot strictly under a reached entry target need not
stay filled: a row that writes a window's parameter may take its last
element. `entryOccupancyKept` proves it, and `entryInnerFilled`, from the same
equality and the entry's fits, `RowOccupied.EntryInnerFilled`. -/
def EntryOccupancyKept : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), d.boundary pre s prior →
    ∀ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j, outsideAct d.f.act t = true →
      slotFilled d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) t = true →
      slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = true

namespace RowFormed

section Composition

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A name an event binds is a name the event names. -/
theorem boundRef_name {e : Ev Ty} {x : String} (h : x ∈ e.boundRefs) : x ∈ e.names := by
  cases e with
  | formRef r p =>
    simp only [Ev.boundRefs, List.mem_singleton] at h
    subst h
    simp [Ev.names]
  | formRange r b lo hi =>
    simp only [Ev.boundRefs, List.mem_singleton] at h
    subst h
    simp [Ev.names]
  | formEntries r m ks i =>
    simp only [Ev.boundRefs, List.mem_singleton] at h
    subst h
    simp [Ev.names]
  | selectRef p v bs =>
    simp only [Ev.boundRefs] at h
    simp only [Ev.names]
    exact List.mem_append_right _ h
  | _ => simp [Ev.boundRefs] at h

/-- A name a node's event binds is no machine name (`namesFormed`). -/
theorem bound_user (d : RowRun C P Ty) {name : String} (mem : name ∈ d.node.evs.flatMap Ev.boundRefs) :
    machineName name = false := by
  obtain ⟨e, he, hb⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body))).2
  have hx := List.all_eq_true.mp hall name (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨d.node, List.mem_of_getElem? d.atNode, List.mem_flatMap.mpr ⟨e, he, boundRef_name hb⟩⟩)))
  simpa using hx

end Composition

/-- `RowFormedPlacesPresent` follows from `RowFormedStep` where every event
boundary is shaped and its valid references selected: a source binding's
record is written at an access of the event that binds it
(`RowRun.sourceRecords`), between the boundaries before and after it. -/
theorem rowFormedPlacesPresent_of_boundaries (step : RowFormedStep)
    (boundaries : ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
      (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), d.boundary pre s prior →
      BoundaryShaped d pre s ∧ BoundarySelected d pre s prior) :
    RowFormedPlacesPresent := by
  intro C P Ty _ _ d x name ts support held mem record ht hb
  rcases (rowPrefixBindings C P Ty d).1.2 x _ ts support record with
    transfer | atomic | ⟨pre, e, post, i, _, split, slot, _, source⟩
  · simp [d.source_not_transfer (bound_user d.toRowRun mem) ts support] at transfer
  · obtain ⟨z, q, g, last, _⟩ := atomicBindMatches_root atomic
    have only := d.toRowRun.atomic_only (Ev.mem_of_getLast? last)
    rw [only] at mem
    simp [Ev.boundRefs] at mem
  · obtain ⟨s, prior, before⟩ := d.boundary_exists pre ⟨e :: post, split.symm⟩
    obtain ⟨shaped, selected⟩ := boundaries C P Ty d pre s prior before
    obtain ⟨lower, index, _⟩ := RowAccess.sourceAt_parts source
    have within : i < e.boundRefs.length := (List.getElem?_eq_some_iff.mp slot).1
    exact step C P Ty d pre e post s prior split before shaped selected x (by omega) (by omega)
      name ts support held mem record ht hb

end RowFormed
end Kernel
