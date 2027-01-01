module

public import Whitefoot.OwnProofs.RowOccupied
public import Whitefoot.OwnProofs.RowLastBinding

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
`OpenStateShapedOnEntry`; `OpenStateShaped.lean` (#1708) proves that one from
the run before the row. `RowFormedStep` (#1638) is proved in
`RowFormedStep.lean` and `EntryOccupancyKept` (#1636) in `EntryOccupancy.lean`.
`RowBoundary.lean` (#1575) proves the boundary clauses together, and
`EntryKeySets.lean` derives `RowFormedPlacesPresent` from them and
`RowFormedStep`.
-/

@[expose] public section


namespace Kernel

section Boundaries

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a value need not fill at the event boundary `pre`: the destination
the row's control writes later, once the node's events have ended. A call and
an update are their node's last event, and the event reads its operands before
it empties the destination, so before it the destination holds its value
[EXEC-2, OWN-17]. -/
def boundaryHoles (d : RowInput C P Ty) (pre : List (Ev Ty)) : List Place :=
  if pre.length < d.node.evs.length then [] else d.ctl.pendingDest

/-- The node goes on after the events `pre`: it has another event, and the row
has no destination to write yet. It is so of every boundary but a completed
row's last (`EndShaped`). -/
def InnerBoundary (d : RowInput C P Ty) (pre : List (Ev Ty)) : Prop :=
  boundaryHoles d pre = [] ∧ pre.length < d.whole.evs.length

/-- The key sets a reference of the activation depends on are held in store
`s`, whatever the reference selects, and none lies in a reference variable of
the activation [PRE-1]. A formation through the reference records them again. -/
def KeySetsHeld (d : RowInput C P Ty) (s : Store) (held : Held)
    (backing : Prop := selectorRootsLive d.R.lent s held = true) : Prop :=
  backing ∧
  ∀ q ∈ held.selectors, ∀ y t, d.b.decl? y = some (t, .ref) → q.root ≠ .binding d.f.act y

/-- The key sets each reference parameter of the running body was passed with
are held in store `s`, as `backing` says it of the parameter [PRE-1]. -/
def PassedKeysHeld (d : RowInput C P Ty) (s : Store) (backing : String → Held → Prop) : Prop :=
  ∀ p ∈ d.b.params, ∀ held, s.root? (.binding d.f.act (entryName p.1)) = some held →
    KeySetsHeld d s held (backing p.1 held)

/-- Each such parameter is live in store `s`, where the objects the entry's
caller keeps hold handles of such objects alone. -/
structure EntryKeySetsHeld (d : RowInput C P Ty) (s : Store) : Prop where
  keys : PassedKeysHeld d s fun _ e => selectorRootsLive d.R.lent s e = true
  closed : Anchors.LentClosed d.R.lent s

/-- Backing of the external entry's saved copy only. Structural exclusion
still applies to every selector. Current holders have their own support,
even when the formal does not occur in the row. -/
def SavedBacking (b : Body Ty) (s : Store) (x : String) (e : Held) : Prop :=
  ∀ q ∈ e.selectors, (q.root.isFrozen = false ∨
    (∃ ty, (x, ty, BindMode.ref) ∈ b.params) ∧ b.inRow x = true) →
    selectorBacked (s.get? q) = true

/-- At the event boundary `pre`, in store `s`, apart from the row's pending
destination after the node's last event (`boundaryHoles`): each live own-mode
binding of the state there has its declared shape (`liveFit`), each entry
target the row reaches has its parameter's (`entryTargetsFit`), and the state
of the statement open on entry have the shape of their bindings' types
(`holdsFitExcept`) [OWN-17, EFF-1, SHARE-2, WIN-1]. These are what a read at
the boundary reaches outside a valid reference's own fit, which
`selectionHoles` exempts at an intermediate cut. -/
def BoundaryShaped (d : RowInput C P Ty) (pre : List (Ev Ty)) (s : Store) : Prop :=
  liveFit d.R.tc s d.b d.f.act (boundaryHoles d pre) (d.captures pre).input = true ∧
  entryTargetsFit d.R.tc s d.b d.f.act (boundaryHoles d pre) = true ∧
  (∀ x t q, x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) →
    boundState d.m.store d.f.act x = some q →
    holdsFitExcept d.R.tc s t q (boundaryHoles d pre) = true)

/-- The last boundary of a row: the node goes on after it, as where the row was
cut before the node's end, or the row's end is shaped, as where it completed
(`RowShape.endShaped`). -/
def EndShaped (d : RowInput C P Ty) : Prop :=
  InnerBoundary d d.node.evs ∨ ∀ s prior, d.boundary d.node.evs s prior → BoundaryShaped d d.node.evs s

/-- What the fit of a selection outside the activation leaves alone at the
event boundary `pre`: the places `selectionHoles` exempts, the row's pending
destination among them only once the node's events have ended
(`boundaryHoles`). Until then no access empties the destination, and a write
outside the activation lies under a reached entry target or in the open
statement's state. -/
def boundarySelectionHoles (d : RowInput C P Ty) (pre : List (Ev Ty)) (name : String) : List Place :=
  rowHoles d.m.store d.b d.f.act (boundaryHoles d pre) ++
    referentHoles (d.ctl.waitingBinder d.node) name (d.b.openState d.j d.m.store d.f.act)

/-- At the event boundary `pre`, in store `s` after the records `prior`, each
reference variable the state there holds valid has a selection (`RowSelected`),
which fits outside the activation but at the holes of the boundary
(`boundarySelectionHoles`), or with no hole where it is in a frozen value, and
whose key sets are held [REF-1, REF-2, PRE-1].
The first part is the holder clause of `RowBoundarySelected`; after the node's
last event it gives the fit. -/
def BoundarySelected (d : RowInput C P Ty) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent) :
    Prop :=
  ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
    ∃ w, RowHolds d.toRowRun h s prior w ∧ KeySetsHeld d s w.held ∧
      ((w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
        heldFits d.R.lent d.R.tc s (boundarySelectionHoles d pre h.name) d.b h.name w.held = true) ∧
      (w.held.intoFrozen = true → heldFits d.R.lent d.R.tc s [] d.b h.name w.held = true)

end Boundaries

/-- The row's first boundary is shaped: the frame's agreement on entry gives
the live bindings' and the reached entry targets' fits (`fitsIn`), and
`OpenStateShapedOnEntry` the open statement's state's
(`RowShape.rowShapeStart_of_openState`). `rowShapeStart` proves it. -/
def RowShapeStart : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (s : Store) (prior : List RowEvent),
    EndShaped d.toInput → d.boundary [] s prior → BoundaryShaped d.toInput [] s

/-- On entry to a row each state of the statement open there has the shape of
the type its binding declares, every part filled [SHARE-2, WIN-1]. The
frame's agreement tells it only of a binding that is still a valid holder,
and an ending statement's edge can invalidate it. A callee may have written
the state at an earlier step, so `openStateShapedOnEntry` proves it by an
induction over the run before the row (`RowContext.history`). -/
def OpenStateShapedOnEntry : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (x : String) (t : Ty) (q : Place),
    x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) →
    boundState d.m.store d.f.act x = some q →
    holdsFitExcept d.R.tc d.m.store t q [] = true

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
    EndShaped d.toInput → d.node.evs = pre ++ e :: post → d.boundary pre s prior → d.boundary (pre ++ [e]) s' prior' →
    BoundaryShaped d.toInput pre s → BoundarySelected d.toInput pre s prior → RowOccupied.BoundaryOccupied d.toInput pre s →
    BoundaryShaped d.toInput (pre ++ [e]) s'

/-- Where the boundary before an event is shaped, its valid references
selected and occupied and the parameters' key sets held, `RowFormedPlacesPresent`'s conclusion holds at each access of the
event (`FormedPlacesPresentAt`): a place a formation selects exists, and a
whole root it selects holds an owned value, from the
fit and typed path of what it starts at, and fits outside the activation
[REF-1, REF-4, OP-4, WIN-1]. `RowFormedStep.rowFormedStep` proves it. -/
def RowFormedStep : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s : Store) (prior : List RowEvent),
    d.node.evs = pre ++ e :: post → d.boundary pre s prior →
    BoundaryShaped d.toInput pre s → EntryKeySetsHeld d.toInput s → BoundarySelected d.toInput pre s prior →
    RowOccupied.BoundaryOccupied d.toInput pre s →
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

end Composition

end RowFormed
end Kernel
