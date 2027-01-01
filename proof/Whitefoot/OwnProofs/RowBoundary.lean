module

public import Whitefoot.OwnProofs.OpenStateShaped
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.OwnProofs.RowKeySets
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.OwnProofs.RowShape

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

* The fit outside the activation (`fit_kept`) is `RowKept.fit_held`'s, as in
  `RowSelection.lean`, but at the reached entry targets and the open state
  alone.
* The occupancy (`filled_kept`) is lost only where the length of the window is
  written, which an end take alone does, and an end take keeps no reference
  under its window (`RowPop.window_noProper_selected`).
* The key sets a selection depends on stay held (`KeySetsHeld`): no access the
  reference survives writes over one (`RowKeySets.rowSelectorsApart`). When
  the row starts they are the arguments' or ones a dependency selects
  (`start_keys`), and the arguments' stay held through the row
  (`entry_keys`).

That the key sets the arguments were passed with are held when the row starts
(`EntryKeySetsHeld`) is a premise, which `EntryKeys` proves by induction over
the run.
-/

@[expose] public section


namespace Kernel
namespace RowBoundary

open SelectionKept ExitHistory ExitFacts RowHeldFit

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- All saved statement bindings have their declared types in the entry
store, even when the corresponding user reference is no longer valid. -/
def EntryStates (d : RowInput C P Ty) : Prop :=
  ∀ x t q, x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) →
      boundState d.m.store d.f.act x = some q → holdsFitExcept d.R.tc d.m.store t q [] = true

/-! ## One selection from access to access -/

section Selection

/-- Each place of the selection that is a slot of a storage in the
activation, or lies strictly under a place of `rowEntryTargets`, is a filled
slot in the store `u`. -/
def Filled (d : RowInput C P Ty) (u : Store) (w : RowSelection Ty) : Prop :=
  ∀ q ∈ w.targets, RowOccupied.Qualifies d q → slotFilled d.R.tc u (d.R.rootTy d.st.frames u) q = true

/-- What an access keeps of the selection `w` of `h`: the selection, the key
sets it depends on (`KeySetsHeld`), its fit outside the activation but at the
places of `rowEntryTargets`, and the occupancy of its slots. An atomic begin has no event after it, so no
formation reads the fit there. -/
def Sound (d : RowInput C P Ty) (h : Holder Ty) (w : RowSelection Ty) (u : Store) (es : List RowEvent) :
    Prop :=
  RowSelected d.toRowRun h u es w ∧ KeySetsHeld d u w.held ∧
  (d.node.beginsAtomic = false →
    (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
    heldFits d.R.lent d.R.tc u (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name w.held = true) ∧
  Filled d u w

/-- Keep the last binding of this holder, including its actual selectors.
A rebind starts a new segment even if it selects the same object. -/
def FrozenOrigin (d : RowInput C P Ty) (h : Holder Ty) (held : Held) (es : List RowEvent) : Prop :=
  (h ∈ d.input.holders ∧ RowFrozen d.toRowRun h d.m.store [] held ∧
    ¬ BindsRoot (.binding d.f.act h.name) es) ∨
  ∃ (x : RowAccess d.toRowRun) (tail : List RowEvent), BindsRoot (.binding d.f.act h.name) x.added ∧
    RowFrozen d.toRowRun h x.after (x.prior ++ x.added) held ∧
    es = (x.prior ++ x.added) ++ tail ∧ ¬ BindsRoot (.binding d.f.act h.name) tail

theorem FrozenOrigin.append {d : RowInput C P Ty} {h : Holder Ty} {held : Held} {es added : List RowEvent}
    (origin : FrozenOrigin d h held es) (free : ¬ BindsRoot (.binding d.f.act h.name) added) :
    FrozenOrigin d h held (es ++ added) := by
  have more {tail : List RowEvent} (old : ¬ BindsRoot (.binding d.f.act h.name) tail) :
      ¬ BindsRoot (.binding d.f.act h.name) (tail ++ added) := by
    rintro ⟨ts, support, record⟩
    rcases List.mem_append.mp record with left | right
    · exact old ⟨ts, support, left⟩
    · exact free ⟨ts, support, right⟩
  rcases origin with ⟨mem, start, old⟩ | ⟨x, tail, binds, atBind, rfl, old⟩
  · exact .inl ⟨mem, start, more old⟩
  · exact .inr ⟨x, tail ++ added, binds, atBind, List.append_assoc _ _ _, more old⟩

/-- What an access keeps of a reference `h` into a frozen object's value: the
reference, the handles and key sets it depends on, and its fit, with no hole.
No slot of it lies in the activation or under a
place a row writes. -/
def FrozenSound (d : RowInput C P Ty) (h : Holder Ty) (u : Store) (es : List RowEvent) : Prop :=
  ∃ held, RowFrozen d.toRowRun h u es held ∧ KeySetsHeld d u held ∧
    heldFits d.R.lent d.R.tc u [] d.b h.name held = true ∧ FrozenOrigin d h held es

/-- What an access keeps of a valid reference, in a frozen value or outside. -/
def HolderSound (d : RowInput C P Ty) (h : Holder Ty) (u : Store) (es : List RowEvent) : Prop :=
  (∃ w, Sound d h w u es) ∨ FrozenSound d h u es

/-- An access that a reference survives keeps the fit of what it selects
outside the activation, but at the places of `rowEntryTargets`. -/
theorem fit_kept (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false) (x : RowAccess d.toRowRun)
    {h : Holder Ty} {w : RowSelection Ty} (survives : x.SurvivesTo h)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (selected : RowSelected d.toRowRun h x.before x.prior w) (keep : x.Keeps h w)
    (out : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true)
    (fit : heldFits d.R.lent d.R.tc x.before (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name w.held = true) :
    heldFits d.R.lent d.R.tc x.after (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name w.held = true := by
  have typed := selected.typed
  rw [RowShape.types_at noBegin x] at typed
  refine RowKept.fit_held (h := h) (foreign_covered d) x (fun z hz => List.mem_append_left _ hz)
    selected.root typed ?_ (RowKept.rowSelectorRootsKeptFromInput C P Ty d x h w keep) fit
  rw [selected.places]
  intro q hq ty tq
  exact guarded d noBegin (traced_here d x survives free selected.root selected.places q hq)
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp out).1 q hq) tq

/-- An access that a reference survives keeps each slot the reference
selects filled. The storage above the slot keeps its type, since the access
replaces no proper ancestor of a selected place, and its descriptor, whose
words only an end take of that window writes. -/
theorem filled_kept (d : RowInput C P Ty) (x : RowAccess d.toRowRun) {h : Holder Ty} {w : RowSelection Ty}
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
  have tests := keepsPathTests_of_keepsTests (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).1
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
      exact RowInvalidation.begin_agree (d.toRowRun.atomic_only he) survives free nr selected.root
        selected.places (p.below [Layout.slots, j]) (.inl hq)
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
    rcases cover_one cover with above | place
    · exact notP above
    obtain ⟨pre, op, dest, post, s, prior, events, boundary, ⟨k, window⟩, sa, atEvent, kind, written⟩ :=
      EntryOccupancy.word_write d x nr hT ne place
    have carried := RowShares.carried_of_unwritten atEvent (by simp [refWrites, Ev.boundRefs, Ev.begun]) survives
    obtain ⟨G, entry⟩ := d.shares
    have shared := RowShares.shared_of_witnesses
      (RowShares.rowBoundaryWitnessesFromInput C P Ty d G entry pre s prior boundary)
    obtain ⟨y, places, base, apart⟩ := RowPop.window_noProper_selected k events boundary shared carried.1
      carried.2.2.1 carried.2.1 atEvent kind written selected
    have no : machineRel.properPrefix k.window (p.below [Layout.slots, j]) = false := by
      rcases (RowPop.aside_of (RowPop.window_unfrozen k) places base apart).1 _ hq with no | ⟨i, _, eq⟩
      · exact no
      · rw [window] at eq
        have len := congrArg (fun p : Place => p.path.length) eq
        simp [Place.below] at len
    have yes : machineRel.properPrefix p (p.below [Layout.slots, j]) = true := by
      simp [machineRel, Place.below, List.isPrefixOf_iff_prefix]
    rw [window, yes] at no
    cases no
  simp only [descriptor, word _ RowEditClass.len_ne_slots, word _ RowEditClass.head_ne_slots,
    word _ RowEditClass.cap_ne_slots]

/-- An access that a reference survives and that does not bind it keeps its
selection sound. -/
theorem step_sound (d : RowInput C P Ty) (x : RowAccess d.toRowRun)
    {h : Holder Ty} {w : RowSelection Ty} (survives : x.SurvivesTo h)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added) (before : Sound d h w x.before x.prior) :
    Sound d h w x.after (x.prior ++ x.added) := by
  obtain ⟨selected, keys, fit, filled⟩ := before
  have keep := (RowInvalidation.rowInvalidationSoundFromInput C P Ty d x h w x.matched survives free selected).keeps
    (RowKeySets.rowSelectorsApartFromInput C P Ty d x h w.held x.matched survives free selected.root)
  exact ⟨rowSelectionKeptFromInput C P Ty d x h w x.matched survives free selected keep,
    ⟨RowKept.rowSelectorRootsKeptFromInput C P Ty d x h w keep keys.1, keys.2⟩,
    fun noBegin out => fit_kept d noBegin x survives free selected keep out (fit noBegin out),
    fun q hq qual => filled_kept d x survives free selected keep hq (filled q hq qual)⟩

/-- The same of a reference into a frozen value. -/
theorem frozen_sound (d : RowInput C P Ty) (x : RowAccess d.toRowRun) {h : Holder Ty} (survives : x.SurvivesTo h)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added) (before : FrozenSound d h x.before x.prior) :
    FrozenSound d h x.after (x.prior ++ x.added) := by
  obtain ⟨held, frozen, keys, fit, origin⟩ := before
  obtain ⟨after, kept⟩ := frozen_step d x h held survives free frozen
    (RowKeySets.rowSelectorsApartFromInput C P Ty d x h held x.matched survives free frozen.root)
  refine ⟨held, after, ⟨?_, keys.2⟩, kept _ fit, origin.append free⟩
  have fits := after.fits
  unfold heldFits at fits
  split at fits
  · exact (Bool.and_eq_true_iff.mp fits).2
  · cases fits

/-- Each slot a reference valid when the row starts selects is filled then:
the slot holds a value, and the binding, the entry target or the open
statement's state above it fits its type. -/
theorem start_filled (d : RowInput C P Ty) (initial : EntryStates d) {h : Holder Ty}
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
  cases frozen : (p.below [Layout.slots, j]).root.isFrozen with
  | true => exact EntryOccupancy.filled_frozen d frozen
  | false =>
  rcases Bool.or_eq_true_iff.mp typed with typed | word
  case inr =>
    -- a descriptor word is no slot of a storage
    cases hT : RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p with
    | none => exact EntryOccupancy.slotFilled_none hT
    | some T =>
      have at' := wordPos_of_typed (fun c hc => const ⟨c, hc⟩) word
      obtain ⟨_, _, e, el⟩ := RowEdit.storage_facts hT
      have ty := RowEdit.slot_types hT el (es := [p.below [Layout.slots, j]])
        (fun x mem => ⟨j, List.mem_singleton.mp mem⟩) _ List.mem_cons_self
      rw [RowEdit.wordPos_typed ty] at at'
      cases at'
  obtain ⟨u, hu, _⟩ := RowKept.typed_walk typed (fun c hc => const ⟨c, hc⟩)
    (RowEdit.typedAt_some (fun c hc => const ⟨c, hc⟩) frozen typed)
  have whole : ∀ T, RowKept.startTy d p.root = some T →
      holdsFitExcept d.R.tc d.m.store T ⟨p.root, []⟩ [] = true →
      slotFilled d.R.tc d.m.store (RowKept.startTy d) (p.below [Layout.slots, j]) = true := by
    intro T hT fitT
    refine EntryOccupancy.filled_of_fit (z := ⟨p.root, []⟩) (U := T) (by simp [RowEdit.addressTy, hT, RowEdit.route])
      fitT (by simp) (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩) ?_ occ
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
    have live := validRootsLiveAfterPrefix C P Ty d.R d.fn d.j d.b d.whole d.input [] d.whole.evs d.reached.1.1
      d.reached.1.2.1 d.body d.atWhole d.state rfl h mem valid w.loc selected.member n lroot
      (by simp [Body.isOwn, declared])
    have agree := d.agrees
    simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agree
    have bound := List.all_eq_true.mp agree.1.1.1.1 n live
    have fitT : holdsFitExcept d.R.tc d.m.store u (Place.binding d.f.act n) [] = true := by
      simpa only [declared] using bound
    exact whole u hu (by rw [root]; exact fitT)
  · rcases List.mem_append.mp ht with hole | opened
    · obtain ⟨V, tv, fv⟩ := EntryOccupancy.entry_above d hole cover ne occ
      exact EntryOccupancy.filled_of_fit
        (CallFill.address_of_typed (fun c hc => const ⟨c, (ov_covers_iff.mp cover).1.trans hc⟩)
          (RowEdit.typedAt_some (fun c hc => const ⟨c, (ov_covers_iff.mp cover).1.trans hc⟩)
            (by rw [← (ov_covers_iff.mp cover).1]; exact frozen) tv) tv) fv (by simp)
        cover ne occ
    · obtain ⟨x, o, hb, binder, hs, rfl, _⟩ := OpenStateRootTyped.opened_binding d.toRowRun opened
      obtain ⟨_, label, _⟩ := OpenStateRootTyped.label_of_opened hb
      have proot : p.root = .state o := (ov_covers_iff.mp cover).1
      obtain ⟨T, declared⟩ := RowEditEvents.atomic_ref d.toRowRun binder
      have shape := initial x T _ hb declared hs
      have last := openStateRootTypedFromInput C P Ty d x T _ hb declared hs
      have first : RowKept.startTy d (.state o) = some T :=
        (congrFun (RowShares.boundary_types d (OpenStateRootTyped.open_no_begin d label) d.finalBoundary)
          (.state o)).symm.trans last
      exact whole T (by rw [proot]; exact first) (by rw [proot]; exact shape)

/-- The key sets the arguments were passed with are held at every event
boundary, since they are when the row starts. -/
theorem entry_keys (d : RowInput C P Ty) (keys : EntryKeySetsHeld d d.m.store) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (cut : d.boundary pre s prior) : EntryKeySetsHeld d s := by
  obtain ⟨_, _, start⟩ := d.toRowRun.boundary_exists [] ⟨d.node.evs, rfl⟩
  obtain ⟨rfl, rfl⟩ := RowShape.start_cut start
  exact RowShape.entry_keys_kept start cut keys

theorem saved_keys (d : RowInput C P Ty) (keys : PassedKeysHeld d d.m.store (SavedBacking d.b d.m.store))
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) : PassedKeysHeld d s (SavedBacking d.b s) := by
  obtain ⟨_, _, start⟩ := d.toRowRun.boundary_exists [] ⟨d.node.evs, rfl⟩
  obtain ⟨rfl, rfl⟩ := RowShape.start_cut start
  exact RowShape.saved_keys_kept start cut keys

/-- The key sets a reference valid when the row starts depends on are held
then, since its referent fits, and none is in a reference variable: each is an
argument's or one a dependency selects at a typed place (`keysShared`). -/
theorem start_keys (d : RowInput C P Ty) (keys : EntryKeySetsHeld d d.m.store) {h : Holder Ty}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) {held : Held}
    (root : d.m.store.root? (.binding d.f.act h.name) = some held)
    (fit : heldFits d.R.lent d.R.tc d.m.store [] d.b h.name held = true) : KeySetsHeld d d.m.store held := by
  refine ⟨?_, fun q hq y t decl eq => ?_⟩
  · unfold heldFits at fit
    split at fit
    · exact (Bool.and_eq_true_iff.mp fit).2
    · cases fit
  obtain ⟨G, shared⟩ := d.shared
  rcases FrozenBindings.KeysOf.cases (shared.2.1 h mem valid held root) hq with frozen | ⟨p, hp, held, root, member⟩ | ⟨_, _, _, v, _, reads⟩
  · rw [eq] at frozen
    cases frozen
  · exact (keys.keys p hp held root).2 q member y t decl eq
  · obtain ⟨u, typed, _⟩ := RowKeyEdits.reads_typed (KeySets.reads_iff.mp reads)
    obtain ⟨T, hT⟩ := root_typed typed
    rw [eq] at hT
    rw [own_of_typed d hT] at decl
    cases decl

/-- A reference valid when the row starts has a sound selection then. -/
theorem start_sound (d : RowInput C P Ty) (keys : EntryKeySetsHeld d d.m.store)
    (initial : EntryStates d) {h : Holder Ty}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) : HolderSound d h d.m.store [] := by
  rcases selected_on_entry d h mem valid with ⟨w, selected, fit⟩ | ⟨held, frozen, fit⟩
  · exact .inl ⟨w, selected, start_keys d keys mem valid selected.root fit,
      fun _ _ => RowFormedStep.heldFits_mono (by simp) fit, start_filled d initial mem valid selected⟩
  · exact .inr ⟨held, frozen, start_keys d keys mem valid frozen.root fit, fit, .inl ⟨mem, frozen, by simp [BindsRoot]⟩⟩

/-- After an access of the row every range a binding holds is of its base. -/
theorem after_ranges (d : RowInput C P Ty) (x : RowAccess d.toRowRun) : rangesWellFormed x.after = true := by
  obtain ⟨tail, whole⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  exact (Bool.and_eq_true_iff.mp (RowPrefixReferencesProof.held_at_cut d d.toRowRun.source_records
    (n := (RowEvent.accesses (x.prior ++ x.added)).length) (by
      rw [whole]
      simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
      omega) (RowPrefix.step x.path x.advance).storeBefore)).2

/-- At the binding write itself the selection is known at its declared
type, even if the same name is written again before the end of the row. -/
theorem recorded_binding (d : RowInput C P Ty) {name : String} {T : Ty}
    (mem : name ∈ d.node.evs.flatMap Ev.boundRefs) (decl : d.b.decl? name = some (T, .ref))
    (x : RowAccess d.toRowRun) {ts : List Place} {support : RefSupport}
    (record : .refBind (.binding d.f.act name) ts support ∈ x.added) :
    EntriesTyped.FrozenBinding d.R.tc x.after (d.R.rootTy d.st.frames x.after) d.f.act name T := by
  obtain ⟨_, _, _, _, _, _, source⟩ := RowFormedStep.record_event d mem x record
  obtain ⟨_, _, _, _, z, _, _, _, pick, _⟩ := source
  have stored : x.after.root? (.binding d.f.act name) = some (z.capture support.selectors) := by
    rw [RowBinding.recorded_write x.advance record pick, Store.root?_setRoot_self]
  refine EntriesTyped.FrozenBinding.of_selection stored (z := z) (by cases z <;> rfl) ?_ ?_
  · cases z with
    | one => rfl
    | elems b es => exact List.all_eq_true.mp (after_ranges d x) _ (ov_root?_mem stored)
  intro frozen
  obtain ⟨_, _, _, pos, _⟩ := RowFormedStep.position_after_record d mem decl x record pick frozen
  exact pos.current

/-- After its last binding a reference has a sound selection, where the
boundary before the binding's event is shaped and selected and the boundaries
up to it are occupied. -/
theorem bound_sound (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (shaped : BoundaryShaped d pre s) (entryKeys : EntryKeySetsHeld d s)
    (selected : BoundarySelected d pre s prior) (x : RowAccess d.toRowRun)
    (lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length)
    (hi : (RowEvent.accesses x.prior).length < (d.captures (pre ++ [e])).accesses)
    (occupied : ∀ pre s prior, d.boundary pre s prior →
      (RowEvent.accesses prior).length ≤ (RowEvent.accesses x.prior).length →
      RowOccupied.BoundaryOccupied d pre s ∧ RowOccupied.EntryInnerFilled d s)
    {h : Holder Ty} (survives : x.SurvivesTo h) (binds : BindsRoot (.binding d.f.act h.name) x.added) :
    HolderSound d h x.after (x.prior ++ x.added) := by
  have here := (occupied pre s prior cut (by
    have at0 : (d.captures pre).accesses = (RowEvent.accesses prior).length :=
      (d.toRowRun.position_of_boundary _ _ _ cut).2.1
    omega)).1
  have present := RowFormedStep.rowFormedStepFromInput C P Ty d pre e post s prior split cut shaped entryKeys
    selected here x lo hi
  have last :=
    RowLastBinding.rowLastBinding_fromInput d (RowShares.rowBoundaryWitnessesFromInput C P Ty d)
      x h present x.matched survives binds
  obtain ⟨ts, support, record⟩ := id binds
  have user : machineName h.name = false := by
    obtain ⟨_, _, _, later, hm, _⟩ := survives
    exact d.toRowRun.prefix_user later.1 hm
  suffices rest : ∀ (held : Held) (targets : List Place),
      x.after.root? (.binding d.f.act h.name) = some held → held.targets = some targets →
      KeySetsHeld d x.after held ∧ (d.node.beginsAtomic = false → targets.all (outsideAct d.f.act) = true →
        heldFits d.R.lent d.R.tc x.after (rowEntryTargets d.m.store d.b d.f.act d.j) d.b h.name held = true) ∧
      (held.intoFrozen = true → heldFits d.R.lent d.R.tc x.after [] d.b h.name held = true) by
    rcases last with ⟨w, chosen⟩ | ⟨held, frozen⟩
    · have rest := rest w.held w.targets chosen.root chosen.places
      exact .inl ⟨w, chosen, rest.1, fun noBegin out => rest.2.1 noBegin (Bool.and_eq_true_iff.mp out).1,
        fun q hq qual => RowOccupied.occupied_of_boundary d x binds chosen occupied q hq qual⟩
    · obtain ⟨z, eq, _⟩ := RowBinding.frozen_start frozen.inside
      have places : held.targets = some z.places := by
        rw [eq]
        cases z <;> rfl
      have rest := rest held z.places frozen.root places
      exact .inr ⟨held, frozen, rest.1, rest.2.2 frozen.inside,
        .inr ⟨x, [], binds, frozen, (List.append_nil _).symm, by simp [BindsRoot]⟩⟩
  intro held targets root places
  rcases d.toRowRun.source_records.2 x _ ts support record with
    atomic | ⟨pre', e', post', i, name, split', slot, hroot, source⟩
  · obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    have begins : d.node.beginsAtomic = true := List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    obtain ⟨o, rfl, rfl⟩ := RowOccupied.atomic_shape atomic
    have write := RowBinding.recorded_write x.advance record (sel := .one ⟨.state o, []⟩) rfl
    have stored : x.after.root? (.binding d.f.act h.name) = some (.ref ⟨.state o, []⟩) := by
      rw [write, Store.root?_setRoot_self] <;> rfl
    have heldEq : held = .ref ⟨.state o, []⟩ := Option.some.inj (root.symm.trans stored)
    refine ⟨?_, fun noBegin _ => ?_, fun into => ?_⟩
    · rw [heldEq]
      exact ⟨rfl, fun _ hq => absurd hq List.not_mem_nil⟩
    · rw [noBegin] at begins
      cases begins
    · rw [heldEq] at into
      cases into
  · have nameEq : name = h.name := ((Root.binding.inj hroot).2).symm
    subst nameEq
    have mem : h.name ∈ d.node.evs.flatMap Ev.boundRefs :=
      List.mem_flatMap.mpr ⟨e', by simp [split'], List.mem_of_getElem? slot⟩
    unfold RowAccess.sourceAt at source
    obtain ⟨_, _, _, _, sel, _, _, _, pick, _⟩ := source
    obtain ⟨ht, hb, recorded⟩ := RowLastBinding.capture_record pick
    have write := RowBinding.recorded_write x.advance record pick
    have stored : x.after.root? (.binding d.f.act h.name) = some (sel.capture support.selectors) := by
      rw [write, Store.root?_setRoot_self]
    have heldEq : held = sel.capture support.selectors := Option.some.inj (root.symm.trans stored)
    have selectors : (sel.capture support.selectors).selectors = support.selectors := by cases sel <;> rfl
    have same : targets = sel.places := by
      have t := places
      rw [heldEq, ht, ← recorded] at t
      exact (Option.some.inj t).symm
    obtain ⟨_, _, apart, keys, fits, whole⟩ := RowFormedStep.formed_present d split cut shaped entryKeys selected here x lo hi mem
      record ht hb
    have sameKeys : ∀ q ∈ support.selectors, x.after.get? q = x.before.get? q := by
      intro q hq
      rw [write]
      exact RowLastBinding.get?_setRoot_other _ _ _ (apart q hq)
    have untouched : sel.places.all (outsideAct d.f.act) = true → ∀ q ∈ sel.places, x.after.get? q = x.before.get? q := by
      intro outs q hq
      have o := List.all_eq_true.mp outs q hq
      rw [write]
      refine RowLastBinding.get?_setRoot_other _ _ _ (fun root => ?_)
      simp [outsideAct, root] at o
    refine ⟨?_, fun _ out => ?_, fun into => ?_⟩
    · rw [heldEq]
      unfold KeySetsHeld at keys ⊢
      rw [selectors] at keys ⊢
      exact ⟨Anchors.live_kept (h := sel.capture support.selectors) (by rw [selectors]; exact sameKeys)
        (.of_roots (RowEdit.advance_frozen x.advance)) keys.1, keys.2⟩
    · have outs : sel.places.all (outsideAct d.f.act) = true := by
        rw [← same]
        exact out
      rw [heldEq, heldFits_capture_same (untouched outs) sameKeys
        (.of_all (RowEdit.frozen_root (RowEdit.advance_frozen x.advance)))]
      exact fits (by rw [← recorded]; exact outs)
    · rw [heldEq] at into ⊢
      have sibs := RowBinding.stored_sibs (ks := support.selectors) (after_ranges d x) stored
      have inside : sel.inFrozen = true := by
        cases sel <;> exact into
      have outs : sel.places.all (outsideAct d.f.act) = true := List.all_eq_true.mpr fun q hq =>
        RowEdit.outside_frozen ((ov_place_frozen sibs hq).trans inside)
      rw [heldFits_capture_same (untouched outs) sameKeys
        (.of_all (RowEdit.frozen_root (RowEdit.advance_frozen x.advance)))]
      exact whole into

end Selection

/-! ## The boundaries in order -/

section Boundaries

/-- A fact of the cuts from one cut on, which each access after it keeps,
holds at each later cut. -/
theorem segment (d : RowRun C P Ty) {Q : Store → List RowEvent → Prop} {row0 : Row P} {s0 : Store}
    {prior0 : List RowEvent}
    (path0 : RowPrefix d.st.reach d.start d.m.store row0 s0 prior0)
    (start : Q s0 prior0) {row : Row P} {s : Store} {prior : List RowEvent}
    (path : RowPrefix d.st.reach d.start d.m.store row s prior)
    (step : ∀ x : RowAccess d, (RowEvent.accesses prior0).length ≤ (RowEvent.accesses x.prior).length →
      (RowEvent.accesses x.prior).length < (RowEvent.accesses prior).length → Q x.before x.prior →
      Q x.after (x.prior ++ x.added))
    (lo : (RowEvent.accesses prior0).length ≤ (RowEvent.accesses prior).length)
    (hi : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length) : Q s prior := by
  suffices all : ∀ n, (RowEvent.accesses prior0).length ≤ n → n ≤ (RowEvent.accesses prior).length →
      ∀ (row' : Row P) (u : Store) (es : List RowEvent),
        RowPrefix d.st.reach d.start d.m.store row' u es →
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

/-- Carry the recorded handle of a surviving holder across a segment
without a rebind. The selector check supplies clearance at each write,
including sibling edits that change the enclosing root. -/
theorem selector_segment (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    {h : Holder Ty} {held : Held} {q : Place} {k : ObjId} {a t : Ty} {z : Sel}
    {row : Row P} {s u : Store} {prior later tail : List RowEvent} {pre : List (Ev Ty)}
    (path : RowPrefix d.st.reach d.start d.m.store row s prior)
    (before : RowFrozen d.toRowRun h s prior held) (member : q ∈ held.selectors)
    (position : EntriesTyped.PositionAt d.R.tc s (d.R.rootTy d.st.frames s) q k a t z)
    (cut : d.boundary pre u later) (mem : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (whole : later = prior ++ tail) (free : ¬ BindsRoot (.binding d.f.act h.name) tail) :
    RowFrozen d.toRowRun h u later held ∧
      EntriesTyped.PositionAt d.R.tc u (d.R.rootTy d.st.frames u) q k a t z := by
  obtain ⟨_, _, _, finish, rest⟩ := id cut
  obtain ⟨_, all⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  refine segment d.toRowRun (Q := fun v es => RowFrozen d.toRowRun h v es held ∧
    EntriesTyped.PositionAt d.R.tc v (d.R.rootTy d.st.frames v) q k a t z)
    path ⟨before, position⟩ finish ?_ ?_ ?_
  · intro x lo hi current
    obtain ⟨middle, left⟩ := RowPrefix.prefix_of_le d.f.point path x.path lo
    obtain ⟨suffix, right⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step x.path x.advance) finish
      (by rw [RowShares.added_count x]; omega)
    have parts : tail = middle ++ (x.added ++ suffix) := by
      apply List.append_cancel_left (as := prior)
      rw [← whole, ← right, ← left]
      simp only [List.append_assoc]
    rw [parts] at free
    have unbound : ¬ BindsRoot (.binding d.f.act h.name) x.added := by
      rintro ⟨ts, support, record⟩
      exact free ⟨ts, support, List.mem_append_right _ (List.mem_append_left _ record)⟩
    have survives : x.SurvivesTo h := by
      refine ⟨pre, u, later, cut, mem, valid, suffix, right.symm, ?_⟩
      rintro ⟨ts, support, record⟩
      exact free ⟨ts, support, List.mem_append_right _ (List.mem_append_right _ record)⟩
    have clear := RowKeySets.rowSelectorsApartFromInput C P Ty d x h held x.matched survives unbound current.1.root
    refine ⟨(frozen_step d x h held survives unbound current.1 clear).1, ?_⟩
    rcases RowKept.edit_of_advance x.advance with same | ⟨wr, edit, _⟩
    · rw [← same]
      exact current.2
    have safe : x.access.place.covers q ≠ true := List.any_eq_false.mp (clear wr) q member
    exact (current.2.edited (.of_roots (RowEdit.advance_frozen x.advance)) edit safe
      (congrFun (RowShares.access_types d noBegin x) q.root)).2
  · rw [whole]
    simp [RowEvent.accesses]
  · rw [all]
    simp [RowEvent.accesses]

/-- A recorded selector supplies the binding's type through the last
surviving access. When lookup instead used a caller path, retain the exact
formation and its snapshot for the inherited-source proof. The lookup
alone gives no permission to keep that caller handle. -/
theorem recorded_at_boundary (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    {h : Holder Ty} {T : Ty} (bound : h.name ∈ d.node.evs.flatMap Ev.boundRefs)
    (decl : d.b.decl? h.name = some (T, .ref))
    (x : RowAccess d.toRowRun) {ts : List Place} {support : RefSupport} {z : Sel}
    (record : .refBind (.binding d.f.act h.name) ts support ∈ x.added)
    (picked : recordSel ts support.base = some z)
    (before : RowFrozen d.toRowRun h x.after (x.prior ++ x.added) (z.capture support.selectors))
    {pre : List (Ev Ty)} {u : Store} {later tail : List RowEvent}
    (cut : d.boundary pre u later) (mem : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (whole : later = (x.prior ++ x.added) ++ tail) (free : ¬ BindsRoot (.binding d.f.act h.name) tail) :
    (EntriesTyped.FrozenBinding d.R.tc u (d.R.rootTy d.st.frames u) d.f.act h.name T ∧
      ∃ q k a, q ∈ support.selectors ∧
        EntriesTyped.PositionAt d.R.tc u (d.R.rootTy d.st.frames u) q k a T z) ∨
    ∃ q k a es e i s p, x.sourceAt es e i h.name ts support ∧
      d.snapshot (d.captures es).accesses = some s ∧ e.formedPlace d.context h.name = some p ∧
      RowEdit.inheritedFrozen s d.f.act (d.captures es).refs p = true ∧
      q ∈ RowEdit.callerPaths s ∧ q ∉ support.selectors ∧
      EntriesTyped.PositionAt d.R.tc x.after (d.R.rootTy d.st.frames x.after) q k a T z := by
  have inside := before.inside
  rw [RowBinding.capture_frozen] at inside
  obtain ⟨q, k, a, pos, source⟩ := RowFormedStep.position_after_record d bound decl x record picked inside
  by_cases listed : q ∈ support.selectors
  · have member : q ∈ (z.capture support.selectors).selectors := by cases z <;> exact listed
    obtain ⟨held, current⟩ := selector_segment d noBegin (RowPrefix.step x.path x.advance)
      before member pos cut mem valid whole free
    refine .inl ⟨EntriesTyped.FrozenBinding.of_selection held.root (z := z) (by cases z <;> rfl)
      ?_ (fun _ => current.current), q, k, a, listed, current⟩
    cases z with
    | one => rfl
    | elems b es => exact List.all_eq_true.mp (RowBinding.boundary_ranges (d := d) cut) _ (ov_root?_mem held.root)
  obtain ⟨es, e, i, s, p, atSource, snap, place, inherited, caller⟩ := source.resolve_left listed
  exact .inr ⟨q, k, a, es, e, i, s, p, atSource, snap, place, inherited, caller, listed, pos⟩

/-- Locate the supporting head at the last binding. For a head in
the selector list, the row itself proves preservation through the cut.
For an unlisted head, retain the exact segment on which the external
source must be protected. -/
theorem FrozenOrigin.position (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    (initial : EntriesTyped.FramePositions d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store)
      d.b d.f.act d.input)
    {h : Holder Ty} {T : Ty} {held : Held} {z : Sel}
    (decl : d.b.decl? h.name = some (T, .ref)) (picked : held.sel? = some z)
    (inside : z.inFrozen = true) {pre : List (Ev Ty)} {u : Store} {later : List RowEvent}
    (cut : d.boundary pre u later) (mem : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (origin : FrozenOrigin d h held later) :
    (∃ q k a, q ∈ held.selectors ∧ EntriesTyped.PositionAt d.R.tc u (d.R.rootTy d.st.frames u) q k a T z) ∨
    ∃ row s prior tail q k a, RowPrefix d.st.reach d.start d.m.store row s prior ∧
      RowFrozen d.toRowRun h s prior held ∧ later = prior ++ tail ∧
      ¬ BindsRoot (.binding d.f.act h.name) tail ∧ q ∉ held.selectors ∧
      EntriesTyped.PositionAt d.R.tc s (d.R.rootTy d.st.frames s) q k a T z := by
  suffices atBind : ∃ row s prior tail q k a, RowPrefix d.st.reach d.start d.m.store row s prior ∧
      RowFrozen d.toRowRun h s prior held ∧ later = prior ++ tail ∧
      ¬ BindsRoot (.binding d.f.act h.name) tail ∧
      EntriesTyped.PositionAt d.R.tc s (d.R.rootTy d.st.frames s) q k a T z by
    obtain ⟨row, s, prior, tail, q, k, a, path, before, whole, free, pos⟩ := atBind
    by_cases member : q ∈ held.selectors
    · exact .inl ⟨q, k, a, member,
        (selector_segment d noBegin path before member pos cut mem valid whole free).2⟩
    exact .inr ⟨row, s, prior, tail, q, k, a, path, before, whole, free, member, pos⟩
  rcases origin with ⟨start, frozen, free⟩ | ⟨x, tail, ⟨ts, support, record⟩, frozen, whole, free⟩
  · obtain ⟨v, y, get, sel, _, replay⟩ := initial h.name T (.inl ⟨h, start, valid, rfl, decl⟩)
    obtain rfl : v = held := Option.some.inj (get.symm.trans frozen.root)
    obtain rfl : y = z := Option.some.inj (sel.symm.trans picked)
    obtain ⟨q, k, a, pos⟩ := replay inside
    exact ⟨_, _, [], later, q, k, a, .entry, frozen, rfl, free, pos⟩
  rcases d.toRowRun.source_records.2 x _ ts support record with
    atomic | ⟨es, e, post, i, name, split, slot, root, source⟩
  · obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    have begins : d.node.beginsAtomic = true := List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩
    cases noBegin.symm.trans begins
  obtain rfl := (Root.binding.inj root).2
  have bound : h.name ∈ d.node.evs.flatMap Ev.boundRefs :=
    List.mem_flatMap.mpr ⟨e, by simp [split], List.mem_of_getElem? slot⟩
  obtain ⟨_, _, _, _, y, _, _, _, pick, _⟩ := source
  have stored := frozen.root
  rw [RowBinding.recorded_write x.advance record pick, Store.root?_setRoot_self] at stored
  have eq : held = y.capture support.selectors := (Option.some.inj stored).symm
  rw [eq] at picked
  obtain rfl : y = z := Option.some.inj ((show (y.capture support.selectors).sel? = some y by
    cases y <;> rfl).symm.trans picked)
  obtain ⟨q, k, a, pos, _⟩ := RowFormedStep.position_after_record d bound decl x record pick inside
  exact ⟨_, _, _, tail, q, k, a, RowPrefix.step x.path x.advance, frozen, whole, free, pos⟩

/-- At every boundary use the current typed selector if recorded.
For a loan, retain the formation proof and the unchanged frozen tree,
without asserting that every candidate caller handle is protected. -/
theorem FrozenOrigin.retained (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    (initial : EntriesTyped.FramePositions d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store)
      d.b d.f.act d.input)
    {h : Holder Ty} {T : Ty} {held : Held} {z : Sel}
    (decl : d.b.decl? h.name = some (T, .ref)) (picked : held.sel? = some z)
    (inside : z.inFrozen = true) {pre : List (Ev Ty)} {u : Store} {later : List RowEvent}
    (cut : d.boundary pre u later) (mem : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (origin : FrozenOrigin d h held later) :
    EntriesTyped.RetainedPosition d.R.tc u T z := by
  obtain ⟨_, _, _, finish, _⟩ := id cut
  rcases FrozenOrigin.position d noBegin initial decl picked inside cut mem valid origin with
    ⟨q, k, a, _, current⟩ | ⟨row, s, prior, _, q, k, a, path, _, _, _, _, position⟩
  · exact ⟨_, _, q, k, a, d.contents finish, current, .of_same (fun _ => rfl) inside⟩
  · have same := (RowEdit.prefix_frozen finish).trans (RowEdit.prefix_frozen path).symm
    exact ⟨_, _, q, k, a, d.contents path, position, .of_same (RowEdit.frozen_root same) inside⟩

/-- A reference valid after an event that records no binding of it was valid
before the event. -/
theorem holder_before (d : RowInput C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s s' : Store}
    {prior prior' tail : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (cut' : d.boundary (pre ++ [e]) s' prior') {h : Holder Ty}
    (mem : h ∈ (d.captures (pre ++ [e])).input.holders) (valid : h.invalid = none)
    (whole : prior' = prior ++ tail) (free : ¬ BindsRoot (.binding d.f.act h.name) tail) :
    h ∈ (d.captures pre).input.holders := by
  by_cases begins : ∃ n q g, e = .atomicBegin n q g
  · obtain ⟨n, q, g, rfl⟩ := begins
    obtain ⟨rfl, _, _⟩ := RowShares.begin_alone (d := d.toRowRun) split
    obtain ⟨_, rfl⟩ := RowShape.start_cut cut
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
      | _ => simp [Ev.begun] at atomic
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
structure BoundarySound (d : RowInput C P Ty) (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent) :
    Prop where
  shaped : BoundaryShaped d pre s
  selected : ∀ h ∈ (d.captures pre).input.holders, h.invalid = none → HolderSound d h s prior

variable {d : RowInput C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}

theorem BoundarySound.occupied (B : BoundarySound d pre s prior) (cut : d.boundary pre s prior) : RowOccupied.BoundaryOccupied d pre s := by
  intro g gm valid
  rcases B.selected g gm valid with ⟨w, chosen, _, _, filled⟩ | ⟨held, frozen, _⟩
  · exact ⟨w.held, w.targets, chosen.root, chosen.places, filled⟩
  obtain ⟨z, eq, inside⟩ := RowBinding.frozen_start frozen.inside
  have sibs := RowBinding.stored_sibs (ks := held.selectors) (RowBinding.boundary_ranges cut)
    (by rw [← eq]; exact frozen.root)
  refine ⟨held, z.places, frozen.root, ?_, fun q hq _ =>
    EntryOccupancy.filled_frozen d ((ov_place_frozen sibs hq).trans inside)⟩
  rw [eq]
  cases z <;> rfl

/-- At a boundary a location of a reference into a frozen value selects it. -/
theorem frozen_holds (cut : d.boundary pre s prior) {g : Holder Ty} (gm : g ∈ (d.captures pre).input.holders)
    (valid : g.invalid = none) {held : Held} (frozen : RowFrozen d.toRowRun g s prior held) :
    ∃ w, w.held = held ∧ RowHolds d.toRowRun g s prior w := by
  obtain ⟨l, member, selection⟩ := RowKeySets.rowFrozenLocatedFromInput C P Ty d pre s prior cut g gm valid held frozen.root
    frozen.inside frozen.ref
  exact ⟨_, rfl, RowHolds.of_frozen frozen member selection⟩

/-- What a sound boundary says of a valid reference, in a frozen value or
outside: a location selects it, the slots it selects are filled, and it fits
with no hole in a frozen value. -/
theorem BoundarySound.holds (B : BoundarySound d pre s prior) (cut : d.boundary pre s prior) {g : Holder Ty}
    (gm : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none) :
    ∃ w, RowHolds d.toRowRun g s prior w ∧ KeySetsHeld d s w.held ∧ Filled d s w ∧
      (w.held.intoFrozen = true → heldFits d.R.lent d.R.tc s [] d.b g.name w.held = true) := by
  rcases B.selected g gm valid with ⟨w, chosen, keys, _, filled⟩ | ⟨held, frozen, keys, fit, _⟩
  · refine ⟨w, chosen.holds, keys, filled, fun into => ?_⟩
    rw [RowEdit.known_unfrozen (RowEdit.selected_known chosen) (fun _ => rfl)] at into
    cases into
  · obtain ⟨w, rfl, chosen⟩ := frozen_holds cut gm valid frozen
    obtain ⟨z, eq, inside⟩ := RowBinding.frozen_start frozen.inside
    have sibs := RowBinding.stored_sibs (ks := w.held.selectors) (RowBinding.boundary_ranges cut)
      (by rw [← eq]; exact frozen.root)
    refine ⟨w, chosen, keys, fun q hq _ => EntryOccupancy.filled_frozen d ?_, fun _ => fit⟩
    refine (ov_place_frozen sibs ?_).trans inside
    have places := chosen.places
    rw [eq] at places
    rw [show z.places = w.targets by cases z <;> exact Option.some.inj places]
    exact hq

theorem BoundarySound.fits (keys : EntryKeySetsHeld d d.m.store) (B : BoundarySound d pre s prior)
    (split : d.node.evs = pre ++ e :: post)
    (cut : d.boundary pre s prior) : BoundarySelected d pre s prior := by
  intro g gm valid
  cases begins : d.node.beginsAtomic with
  | false =>
    rcases B.selected g gm valid with ⟨w, chosen, held, fit, _⟩ | ⟨held, frozen, keys, fit, _⟩
    · refine ⟨w, chosen.holds, held, fun out => ?_, fun into => ?_⟩
      · rw [RowFormedStep.holes_eq d split begins]
        exact fit begins out
      · rw [RowEdit.known_unfrozen (RowEdit.selected_known chosen) (fun _ => rfl)] at into
        cases into
    · obtain ⟨w, rfl, chosen⟩ := frozen_holds cut gm valid frozen
      exact ⟨w, chosen, keys, fun _ => RowFormedStep.heldFits_mono (by simp) fit, fun _ => fit⟩
  | true =>
    obtain ⟨ev, hev, isBegin⟩ := List.any_eq_true.mp begins
    obtain ⟨n, q, gd, rfl⟩ : ∃ n q gd, ev = .atomicBegin n q gd := by
      cases ev with
      | atomicBegin n q gd => exact ⟨n, q, gd, rfl⟩
      | _ => simp at isBegin
    have len := congrArg List.length (split.symm.trans (d.toRowRun.atomic_only hev))
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    obtain rfl : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨rfl, rfl⟩ := RowShape.start_cut cut
    have here : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    have at_ := gm
    rw [here] at gm
    rcases selected_on_entry d g gm valid with ⟨w, chosen, fit⟩ | ⟨held, frozen, fit⟩
    · exact ⟨w, chosen.holds, start_keys d keys gm valid chosen.root fit,
        fun _ => RowFormedStep.heldFits_mono (by simp) fit, fun _ => fit⟩
    · obtain ⟨w, rfl, chosen⟩ := frozen_holds cut at_ valid frozen
      exact ⟨w, chosen, start_keys d keys gm valid frozen.root fit,
        fun _ => RowFormedStep.heldFits_mono (by simp) fit, fun _ => fit⟩

/-- Induct only as far as the supplied shape steps. In particular a strict
prefix needs no shape hypothesis for the last event. -/
theorem sound_through (d : RowInput C P Ty) (keys : EntryKeySetsHeld d d.m.store)
    (initial : EntryStates d) (limit : Nat)
    (start : ∀ s prior, d.boundary [] s prior → BoundaryShaped d [] s)
    (advance : ∀ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s u : Store) (prior later : List RowEvent),
      (pre ++ [e]).length ≤ limit →
      d.node.evs = pre ++ e :: post → d.boundary pre s prior → d.boundary (pre ++ [e]) u later →
      BoundaryShaped d pre s → BoundarySelected d pre s prior → RowOccupied.BoundaryOccupied d pre s →
      BoundaryShaped d (pre ++ [e]) u) :
    ∀ n (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), pre.length = n → d.boundary pre s prior →
      n ≤ limit → BoundarySound d pre s prior := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro pre s prior len cut leLimit
  rcases List.eq_nil_or_concat pre with rfl | ⟨pre0, e, rfl⟩
  · refine ⟨start s prior cut, fun h mem valid => ?_⟩
    obtain ⟨rfl, rfl⟩ := RowShape.start_cut cut
    have here : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    rw [here] at mem
    exact start_sound d keys initial mem valid
  rw [List.concat_eq_append] at len cut ⊢
  obtain ⟨⟨post, whole⟩, _⟩ := id cut
  have split : d.node.evs = pre0 ++ e :: post := by rw [← whole]; simp
  obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists pre0 ⟨e :: post, split.symm⟩
  have shorter0 : pre0.length < n := by rw [← len]; simp
  have B0 := ih pre0.length shorter0 pre0 s0 prior0 rfl cut0 (Nat.le_trans (Nat.le_of_lt shorter0) leLimit)
  have c0 : (d.captures pre0).accesses = (RowEvent.accesses prior0).length :=
    (d.toRowRun.position_of_boundary _ _ _ cut0).2.1
  have c1 : (d.captures (pre0 ++ [e])).accesses = (RowEvent.accesses prior).length :=
    (d.toRowRun.position_of_boundary _ _ _ cut).2.1
  have mono := RowShares.accesses_le d.toRowRun pre0 [e]
  have fits0 := B0.fits keys split cut0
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
    exact ⟨(ih _ shorter pre' s' prior' rfl cut' (Nat.le_trans (Nat.le_of_lt shorter) leLimit)).occupied cut', entryInnerFilled d cut'⟩
  refine ⟨advance pre0 e post s0 s prior0 prior (by rw [len]; exact leLimit) split cut0 cut B0.shaped fits0
    (B0.occupied cut0), fun h mem valid => ?_⟩
  have total : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length := by
    have more := RowShares.accesses_le d.toRowRun (pre0 ++ [e]) post
    rw [whole, (d.capturePositions d.node.evs).2.1, ← d.toRowRun.access_count] at more
    omega
  obtain ⟨_, _, _, path0, _⟩ := id cut0
  obtain ⟨_, _, _, path, _⟩ := id cut
  have carried := segment d.toRowRun
    (Q := fun u es => ∀ tail, prior = es ++ tail → ¬ BindsRoot (.binding d.f.act h.name) tail →
      HolderSound d h u es) path0
    (fun tail at0 free => B0.selected h (holder_before d split cut0 cut mem valid at0 free) valid) path
    (fun x lo hi before tail at' free => by
      have survives : x.SurvivesTo h := ⟨_, s, prior, cut, mem, valid, tail, at', free⟩
      by_cases binds : BindsRoot (.binding d.f.act h.name) x.added
      · exact bound_sound d split cut0 B0.shaped (entry_keys d keys cut0) fits0 x (by omega) (by omega)
          (fun pre' s' prior' cut' le => occupied pre' s' prior' cut' (by omega)) survives binds
      · have sound := before (x.added ++ tail) (at'.trans (List.append_assoc _ _ _)) (by
          rintro ⟨ts, base, record⟩
          rcases List.mem_append.mp record with here | later
          · exact binds ⟨ts, base, here⟩
          · exact free ⟨ts, base, later⟩)
        exact sound.imp (fun ⟨w, sound⟩ => ⟨w, step_sound d x survives binds sound⟩) (frozen_sound d x survives binds))
    (by omega) total
  exact carried [] (List.append_nil _).symm (by simp [BindsRoot])

/-- Every event boundary of the row is sound, by induction over the node's
events, whether the row completed or was cut before its node ended
(`EndShaped`). -/
theorem boundary_sound (d : RowContext C P Ty) (keys : EntryKeySetsHeld d.toInput d.m.store) (last : EndShaped d.toInput) :
    ∀ n (pre : List (Ev Ty)) (s : Store) (prior : List RowEvent), pre.length = n → d.boundary pre s prior →
      BoundarySound d.toInput pre s prior := by
  intro n pre s prior len cut
  exact sound_through d.toInput keys (openStateShapedOnEntry C P Ty d) n
    (fun u es => rowShapeStart C P Ty d u es last)
    (fun p e post u v es fs _ => RowShape.rowShapeStep C P Ty d p e post u v es fs last)
    n pre s prior len cut (Nat.le_refl _)

/-- Each place of `rowEntryTargets` strictly inside a place a valid reference
selects outside the activation is a filled slot at the boundary: it was one
when the row started, under what the selection is traced to
(`OuterEntry.target_traced`), and the row keeps it. -/
theorem inner_entry (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {h : Holder Ty} (mem : h ∈ (d.captures pre).input.holders)
    (valid : h.invalid = none) {w : RowSelection Ty} (selected : RowHolds d.toRowRun h s prior w) :
    ∀ q ∈ w.targets, outsideAct d.f.act q = true → ∀ t ∈ rowEntryTargets d.m.store d.b d.f.act d.j,
      q.covers t = true → t ≠ q → slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = true := by
  intro q hq out t ht cover ne
  rcases List.mem_append.mp ht with hole | opened
  · rcases EntryOccupancy.slot_cases (tc := d.R.tc) t with any | ⟨p, j, rfl⟩
    · exact any _ _
    rw [EntryOccupancy.occupancy_kept d cut hole]
    have troot := (ov_covers_iff.mp cover).1
    cases nf : q.root.isFrozen with
    | true => exact EntryOccupancy.filled_frozen d (by rw [troot]; exact nf)
    | false =>
    rcases OuterEntry.target_traced d cut mem valid selected.root selected.places q hq nf with
      inside | ⟨c, hc⟩ | ⟨z, hz, zc⟩ | ⟨⟨o, ho⟩, begins⟩ | source | ⟨free, _⟩
    · rw [out] at inside
      cases inside
    · exact EntryOccupancy.filled_constant d (troot.trans hc) (EntryOccupancy.entry_present d hole)
    · refine EntryOccupancy.inner_filled d hole hz (ov_covers_trans zc cover) ?_
      rintro rfl
      exact ne (covers_antisymm zc cover)
    · have no := (d.entry_state hole (troot.trans ho)).2
      rw [begins] at no
      cases no
    · by_cases const : ∃ c, q.root = .constant c
      · obtain ⟨c, hc⟩ := const
        exact EntryOccupancy.filled_constant d (troot.trans hc) (EntryOccupancy.entry_present d hole)
      · exact OuterEntry.counted d hole source cover (fun eq => ne eq.symm) (fun c hc => const ⟨c, hc⟩) nf
    · exact absurd (free _ hole cover).symm ne
  · obtain ⟨_, _, _, _, rfl, _⟩ := Body.mem_openState opened
    rfl

end Boundaries

end RowBoundary

end Kernel
