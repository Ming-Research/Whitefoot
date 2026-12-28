import Whitefoot.OwnProofs.OpenBelow
import Whitefoot.OwnProofs.RowInvalidation
import Whitefoot.OwnProofs.RowOuterEntry
import Whitefoot.OwnProofs.RowReads
import Whitefoot.OwnProofs.StateRuns
import Whitefoot.OwnProofs.WriteSource

/-!
# Part L4, block D, part 6b: an access keeps the selection of a reference

`RowSelectionKept`, for every program. `RowKept.lean` has the clauses of one
access; here are the facts of the machine and of the node they read.

* The last record of the reference is what its binding holds before the access
  (`ExitHistory.recordedBefore`).
* The declared types of the roots change only at an atomic begin, which gives
  the state it opens a type. A reference that survives the begin selects no
  state (`RowInvalidation.begin_not_state`), so its types are the ones it had
  (`types_kept`).
* The fit outside the activation is `RowKept.fit_held`'s, for the roots of
  other activations and the states no statement binding of this body selected
  when the row started (`Foreign`): a write at such a root is one the row
  covers (`state_write`). A selected place at any other root is under a reached
  entry target or in the open statement's state (`guarded`), since a state a
  valid reference selects is the open statement's or an entry target's, and no
  statement binding selects an entry target's (`OpenBelow.binder_unnamed`).
  An atomic begin writes its binder alone, a binding of the activation.
-/

namespace Kernel
namespace SelectionKept

open ExitHistory ExitFacts RowHeldFit

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## Writes to an object's state -/

section Writes

/-- A write at an object's state lies under a reached entry target, or the
state is one a statement binding of the body selected when the row started
(`WriteSource.write_origin`). -/
theorem state_write (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (wr : x.access.writes = true) {o : ObjId}
    (root : x.access.place.root = .state o) :
    (∃ q ∈ rowHoles d.m.store d.b d.f.act [], q.covers x.access.place = true ∧
      ∃ ty, typedAt d.R.tc d.m.store (RowKept.startTy d) ty q = true) ∨
    ∃ y ∈ d.b.atomicBinders, RootPoints d.m.store d.f.act y (.state o) := by
  cases WriteSource.write_origin d x wr with
  | entry e mem writes q selected cover => exact .inl (RowKept.entry_covered d mem writes selected cover)
  | own y own => cases root.symm.trans own
  | statement y binder o' here bound =>
    obtain rfl : o = o' := Root.state.inj (root.symm.trans here)
    obtain ⟨ks, bound⟩ := bound
    exact .inr ⟨y, binder, .ref ⟨.state o, []⟩ ks, [⟨.state o, []⟩], bound, rfl,
      .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩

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
theorem foreign_covered (d : RowContext C P Ty) :
    RowKept.Covered d (Foreign d) d.m.store := by
  intro a ha wr out
  rcases out with out | ⟨o, root, unbound⟩
  · exact RowKept.entry d a ha wr out
  · obtain ⟨x, rfl⟩ := access_of d.toRowRun ha
    rcases state_write d x wr root with cover | ⟨y, hy, pts⟩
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
    (places : held.targets = some ts) :
    ∀ q ∈ ts, q.root.isFrozen = false → OuterEntry.Traced d q := by
  obtain ⟨pre, s, prior, cut, mem, valid, tail, whole, later⟩ := survives
  intro q hq nf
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
    exact .inr (.inr (.inr (.inr (.inl ⟨h, OuterEntry.valid_before d cut mem valid none, valid, held, init, q,
      by rw [places]; exact hq, ov_covers_refl q⟩))))
  · obtain ⟨tail', full⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
    exact (OuterEntry.records_traced d h.name ts held.support (by rw [full]; simp [rec])
      (d.toRowRun.prefix_user cut.1 mem)).1 q hq nf

/-- The row cannot break the fit of a traced place outside the activation
but at its entry targets: a state such a place is in is the open statement's
or one an entry target selects (`frameStateOrigins`). -/
theorem guarded (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) {q : Place}
    (traced : q.root.isFrozen = false → OuterEntry.Traced d q) (out : outsideAct d.f.act q = true) {u : Store} {ty : Ty}
    (typed : placeTyped d.R.tc u (RowKept.startTy d) ty q = true) :
    RowKept.Guarded (Foreign d) (rowEntryTargets d.m.store d.b d.f.act d.j) q := by
  cases nf : q.root.isFrozen with
  | true => exact .inl (.inl nf)
  | false =>
  have traced := traced nf
  have named : (∃ c, q.root = .constant c) ∨ (∃ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers q = true) ∨
      ∀ o, q.root = .state o → OuterEntry.StateNamed d o := by
    rcases traced with inside | const | hole | ⟨_, begins⟩ | ⟨g, gm, gv, hg, hr, t, ht, tq⟩ | ⟨_, named⟩
    · rw [out] at inside
      cases inside
    · exact .inl const
    · exact .inr (.inl hole)
    · exact .inr (.inr fun _ _ => .inl begins)
    · refine .inr (.inr fun o root => .inr (.inr ⟨g, gm, gv, hg, hg.targets.getD [], hr, ?_, .inl (.inl ⟨t, ht,
        (ov_covers_iff.mp tq).1.symm.trans root⟩)⟩))
      cases hts : hg.targets with
      | none => simp [hts] at ht
      | some ts => rfl
    · exact .inr (.inr named)
  rcases named with const | ⟨z, hz, zc⟩ | named
  · exact .inl (.inr const)
  · exact .inr (.inl ⟨z, List.mem_append_left _ hz, zc⟩)
  cases hqr : q.root with
  | binding a n => exact .inr (.inr (.inl ⟨a, n, hqr, by simpa [outsideAct, hqr] using out⟩))
  | constant c => exact .inl (.inr ⟨c, hqr⟩)
  | frozen o => rw [hqr] at nf; cases nf
  | word o => simp [placeTyped, wordTyped, typedAt, hqr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
  | state o =>
    have unbound : ExitFacts.entryRecords d.m.trace d.f.act d.b o →
        RowKept.Guarded (Foreign d) (rowEntryTargets d.m.store d.b d.f.act d.j) q := fun recorded =>
      .inr (.inr (.inr ⟨o, hqr, fun y hy pts =>
        OpenBelow.binder_unnamed d.reached d.running d.point d.body hy pts (.inl recorded)⟩))
    rcases named o hqr with begins | ⟨x, held, ts, root, targets, used⟩ | ⟨g, gm, gv, held⟩
    · rw [noBegin] at begins
      cases begins
    · obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt d.reached _ held ts root targets
      exact unbound ⟨x, k, ts, held.support, last, used⟩
    obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
    have top : d.f ∈ d.st.frames := by rw [frames]; exact List.mem_cons_self
    have origins := frameStateOrigins atomicStackHolds C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
      d.running.2.2.1 d.f top d.fn d.j d.b d.input d.point d.body d.state
    rcases origins o ⟨g, gm, gv, held⟩ with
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
    · exact unbound recorded

end Targets

/-! ## The clauses of one selection -/

section Kept

variable {d : RowContext C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty} {w : RowSelection Ty}

/-- A node that begins an atomic statement has no other event. -/
theorem begin_only (d : RowContext C P Ty) (begins : d.node.beginsAtomic = true) :
    ∃ n p g, d.node.evs = [.atomicBegin n p g] := by
  obtain ⟨e, he, isBegin⟩ := List.any_eq_true.mp begins
  cases e with
  | atomicBegin n p g => exact ⟨n, p, g, d.toRowRun.atomic_only he⟩
  | _ => simp at isBegin

/-- The selection before an access that is no read, under the declared types
of the roots after it. -/
theorem types_kept (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (before : RowSelected d.toRowRun h x.before x.prior w) (nr : x.access.kind ≠ .read)
    (nd : .deref ∉ w.loc.known.steps) (wf : rangesWellFormed x.before = true)
    (words : wordsKept d.R.tc (d.R.val d.m d.f) x.before d.f.act h.name x.access w = true) :
    let rt := d.R.rootTy d.st.frames x.after
    w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before rt d.b h ∧
      RowEdit.classified d.R.tc x.before rt x.access
        (w.loc.knownStorageStep d.R.tc (d.R.val d.m d.f) x.before d.f.act) ∧
      holderTyped d.R.tc x.before rt d.b d.f.act h = true := by
  dsimp only
  have known := RowEdit.selected_known before
  cases begins : d.node.beginsAtomic with
  | false =>
    rw [RowShares.access_types d begins x]
    exact ⟨known, RowKept.classify x x.matched words, before.typed⟩
  | true =>
    obtain ⟨n, p, g, only⟩ := begin_only d begins
    have outside := RowInvalidation.begin_not_state only survives free nr before.root before.places
    have agree : ∀ r, (∀ o, r ≠ .state o) →
        d.R.rootTy d.st.frames x.after r = d.R.rootTy d.st.frames x.before r :=
      fun r hr => RowShares.rootTy_off_state d.R d.st.frames x.before x.after hr
    refine ⟨RowShares.known_moved known (RowEdit.known_outside known fun _ => rfl) nd wf (fun q hq => agree _ (outside q hq))
      (fun _ _ => rfl) (fun _ => rfl), ?_, ?_⟩
    · exact .inr (.inl (by rw [(RowShares.begin_write d only x nr).1]; rfl))
    · refine RowKept.typed_held before.root before.root ?_ ?_ before.typed <;> rw [before.places]
      · intro q hq ty tq
        rw [EntriesTyped.typedAt_root (agree _ (outside q (.inl hq)))]
        exact tq
      · intro q hq ty tq
        exact (wordTyped_congr (agree _ (outside q (.inl hq))) rfl).trans tq

/-- An entry target or the open state is among the places a selection's fit
exempts. -/
theorem entry_exempt {name : String} {z : Place} (hz : z ∈ rowEntryTargets d.m.store d.b d.f.act d.j) :
    z ∈ selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl name := by
  have more : ∀ (waiting : Option (String × Place)) (holes : List Place), z ∈ holes →
      z ∈ referentHoles waiting name holes := by
    intro waiting holes hz
    cases waiting with
    | none => exact hz
    | some pair =>
      obtain ⟨y, q⟩ := pair
      show z ∈ (if y == name then q :: holes else holes)
      split
      · exact List.mem_cons_of_mem _ hz
      · exact hz
  rcases List.mem_append.mp hz with hole | opened
  · exact List.mem_append_left _ (List.mem_append_right _ hole)
  · exact List.mem_append_right _ (more _ _ opened)

/-- The fit outside the activation, but at the places the row may leave
incomplete. -/
theorem fits_kept (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (before : RowSelected d.toRowRun h x.before x.prior w) (nr : x.access.kind ≠ .read)
    (edit : RowKept.Edit x.before x.after x.access.place) (keep : x.Keeps h w)
    (out : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true) :
    heldFits d.R.tc x.after (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) d.b h.name w.held =
      true := by
  have outs : ∀ q ∈ w.targets, outsideAct d.f.act q = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp out).1
  cases begins : d.node.beginsAtomic with
  | false =>
    have typed := before.typed
    rw [RowShape.types_at begins x] at typed
    refine RowKept.fit_held (h := h) (foreign_covered d) x
      (fun z hz => entry_exempt (List.mem_append_left _ hz)) before.root typed ?_
      (RowKept.rowSelectorRootsKept C P Ty d x h w keep) (before.fits out)
    rw [before.places]
    intro q hq ty tq
    rcases guarded d begins (traced_here d x survives free before.root before.places q hq) (outs q hq) tq with
      const | ⟨z, hz, cover⟩ | foreign
    · exact .inl const
    · exact .inr (.inl ⟨z, entry_exempt hz, cover⟩)
    · exact .inr (.inr foreign)
  | true =>
    obtain ⟨n, p, g, only⟩ := begin_only d begins
    have place := (RowShares.begin_write d only x nr).1
    have wr : x.access.writes = true := by simpa [Access.writes] using nr
    have tests := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).1
    have elsewhere : ∀ q : Place, q.root ≠ .binding d.f.act n → x.after.get? q = x.before.get? q := by
      intro q apart
      have uncovered : x.access.place.covers q ≠ true := by
        intro cover
        apply apart
        rw [(ov_covers_iff.mp cover).1, place]
        rfl
      rcases edit.at_place uncovered with eq | ⟨_, _, l, _, _, _, addr, _⟩
      · exact eq.symm
      · exact absurd (by rw [place] at addr; exact (congrArg Place.root addr).symm) apart
    have same : ∀ q ∈ w.targets, x.after.get? q = x.before.get? q := by
      intro q hq
      apply elsewhere
      intro root
      have := outs q hq
      simp [outsideAct, root] at this
    have sameKeys : ∀ q ∈ w.held.selectors, x.after.get? q = x.before.get? q := by
      intro q hq
      apply elsewhere
      intro root
      apply RowKept.selector_not_covered tests wr hq
      rw [place]
      exact ov_covers_iff.mpr ⟨root, List.nil_prefix⟩
    have kept : HandlesKept x.before x.after := .of_all (RowEdit.frozen_root (RowEdit.advance_frozen x.advance))
    have fit := before.fits out
    have places := before.places
    cases hh : w.held with
    | owned v => rw [hh] at places; cases places
    | ref q ks =>
      rw [hh] at places fit sameKeys
      have eq : [q] = w.targets := Option.some.inj places
      exact (heldFits_capture_same (sel := .one q) (ks := ks)
        (fun z hz => same z (by rw [← eq]; exact hz)) sameKeys kept).trans fit
    | range base es ks =>
      rw [hh] at places fit sameKeys
      have eq : es = w.targets := Option.some.inj places
      exact (heldFits_capture_same (sel := .elems base es) (ks := ks)
        (fun z hz => same z (by rw [← eq]; exact hz)) sameKeys kept).trans fit

end Kept

end SelectionKept

open SelectionKept in
/-- An access that a reference survives, that does not bind it and that keeps
its selection leaves the same selection after it. -/
theorem rowSelectionKept : RowSelectionKept := by
  intro C P Ty _ _ d x h w _ survives free before keep
  have tests := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).1
  have words := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).2
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedBefore x _ _ _ before.root before.places
  have pathTests := keepsPathTests_of_keepsTests tests
  have trace := RowKept.valid (ExitHistory.recording d.reached) ⟨i, last⟩ before.valid free tests
  have same (eq : x.before = x.after) : RowSelected d.toRowRun h x.after (x.prior ++ x.added) w := by
    refine RowSelected.intro ?_ before.places before.member ?_ ?_ trace ?_ ?_ ?_ ?_
    all_goals rw [← eq]
    · exact before.root
    · exact before.selection
    · exact before.existsAt
    · exact before.typed
    · exact before.fits
    · exact before.2.1
    · exact before.2.2
  rcases RowKept.edit_of_advance x.advance with eq | ⟨wr, edit, _⟩
  · exact same eq
  rcases edit with eq | ⟨value, hput⟩
  · exact same eq
  have edit : RowKept.Edit x.before x.after x.access.place := .inr ⟨value, hput⟩
  have nr : x.access.kind ≠ .read := by
    intro read
    simp [Access.writes, read] at wr
  have law : LawfulCells d.R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
    exact law
  have resolved : .deref ∉ w.loc.known.steps := by
    obtain ⟨_, _, _, cut, hm, _⟩ := id survives
    exact (RowEdit.witness_resolved (d := d.toRowRun) cut.1 hm before.member).1
  have wf : rangesWellFormed x.before = true :=
    (Bool.and_eq_true_iff.mp ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).2).2
  obtain ⟨known, classified, typed⟩ := types_kept survives free before nr resolved wf words
  obtain ⟨_, _, after⟩ := (RowEdit.rowEditWalk P Ty d.R.tc (d.R.val d.m d.f) (d.R.rootTy d.st.frames x.after) d.b
    d.f.act d.strand (d.m.originOf d.strand) d.st.reach x.row x.next x.before x.after x.access x.added
    h w law wf x.advance resolved
    (RowKept.bindings_kept before hput words) pathTests
    (RowEdit.known_outside known fun _ => rfl)).1 known classified
  obtain ⟨root, places, member, selection, qualified, knownAfter⟩ := after
  have safe := fun q (m : q ∈ w.targets) => RowKept.protected_targets pathTests wr m
  refine RowSelected.intro root places member selection ?_ trace ?_
    (fits_kept survives free before nr edit keep) qualified knownAfter
  · exact List.all_eq_true.mpr fun q m =>
      edit.existsAt (safe q m) (List.all_eq_true.mp before.existsAt q m)
  · refine RowKept.typed_held before.root root ?_ ?_ typed <;> rw [before.places]
    · exact fun q m _ => edit.typed (safe q m)
    · exact fun q m _ => edit.word (safe q m)

/-- An access keeps a reference into a frozen value: it writes no such value, and
nothing the reference depends on. The values the reference selects keep their
shape whatever other places are exempt from it. -/
theorem frozen_step {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty) (x : RowAccess d.toRowRun)
    (h : Holder Ty) (held : Held) (survives : x.SurvivesTo h) (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (before : RowFrozen d.toRowRun h x.before x.prior held)
    (safe : x.access.writes = true → held.selectors.any x.access.place.covers = false) :
    RowFrozen d.toRowRun h x.after (x.prior ++ x.added) held ∧
      ∀ K, heldFits d.R.tc x.before K d.b h.name held = true → heldFits d.R.tc x.after K d.b h.name held = true := by
  obtain ⟨root, inside, ref, existsAt, valid, typed, fits⟩ := before
  obtain ⟨z, eq, inside'⟩ := RowBinding.frozen_start inside
  have wf : rangesWellFormed x.before = true :=
    (Bool.and_eq_true_iff.mp ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).2).2
  have sibs := RowBinding.stored_sibs (ks := held.selectors) wf (by rw [← eq]; exact root)
  have frozen : ∀ q ∈ z.places, q.root.isFrozen = true := fun q hq => (ov_place_frozen sibs hq).trans inside'
  have places : held.targets = some z.places := by
    rw [eq]
    cases z <;> rfl
  have base : ∀ b ∈ held.base, b.root.isFrozen = true := by
    intro b hb
    rw [eq] at hb
    cases z with
    | one => cases hb
    | elems c es =>
      obtain rfl : c = b := Option.some.inj hb
      exact inside'
  let w : RowSelection Ty := ⟨held, z.places, .path ⟨.binding h.name, []⟩⟩
  have apart (nr : x.access.kind ≠ .read) {q : Place} (hq : q.root.isFrozen = true) :
      x.access.place.covers q = false := by
    refine Bool.eq_false_iff.mpr fun cover => ?_
    have same := ov_frozen_covers cover
    rw [hq, x.unfrozen nr] at same
    cases same
  have tests : keepsTests d.strand (d.m.originOf d.strand) x.access w = true := by
    refine keepsTests_of_path ?_ safe
    cases hk : x.access.kind with
    | read => exact RowEditAccess.keeps_read hk _ _ _
    | write =>
      have nr : x.access.kind ≠ .read := by rw [hk]; decide
      exact RowEditAccess.keeps_write (.inl hk) w _ _
        (fun q hq => RowEditClass.proper_of_covers (apart nr (frozen q hq))) fun b hb => apart nr (base b hb)
    | consume =>
      have nr : x.access.kind ≠ .read := by rw [hk]; decide
      cases hm : x.access.updateTarget with
      | true =>
        exact RowEditAccess.keeps_write (.inr ⟨hk, hm⟩) w _ _
          (fun q hq => RowEditClass.proper_of_covers (apart nr (frozen q hq))) fun b hb => apart nr (base b hb)
      | false =>
        exact RowEditAccess.keeps_consume hk hm w _ _ (fun q hq => apart nr (frozen q hq))
          fun b hb => apart nr (base b hb)
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedBefore x _ _ _ root places
  have trace := RowKept.valid (w := w) (ExitHistory.recording d.reached) ⟨i, last⟩ valid free tests
  by_cases read : x.access.kind = .read
  · have same : x.after = x.before := x.advance.read_store read
    rw [same] at trace ⊢
    exact ⟨⟨root, inside, ref, existsAt, trace, typed, fits⟩, fun _ old => old⟩
  have kept : ∀ q : Place, q.root.isFrozen = true → x.after.root? q.root = x.before.root? q.root := fun q hq =>
    RowShares.root_after x.advance fun e => by
      have nf := x.unfrozen read
      rw [e, hq] at nf
      cases nf
  have root' : x.after.root? (.binding d.f.act h.name) = some held :=
    (RowShares.root_after x.advance (RowInvalidation.binding_kept survives free ref read)).trans root
  have keptFits : ∀ K, heldFits d.R.tc x.before K d.b h.name held = true →
      heldFits d.R.tc x.after K d.b h.name held = true := by
    intro K fits
    unfold heldFits at fits ⊢
    split at fits
    · simp only [Bool.and_eq_true] at fits ⊢
      refine ⟨?_, ?_⟩
      · have sel : held.sel? = some z := by
          rw [eq]
          cases z <;> rfl
        rw [sel, selFitsExcept_same fun q hq => RowOperands.get_congr (kept q (frozen q hq)), ← sel]
        exact fits.1
      · rcases RowKept.edit_of_advance x.advance with same | ⟨wr, edit, _⟩
        · rw [← same]
          exact fits.2
        · exact RowKept.live_heads (fun q mem => edit.head (RowKept.selector_not_covered tests wr mem))
            (.of_roots (RowEdit.advance_frozen x.advance)) fits.2
    · cases fits
  have fits' := keptFits _ fits
  refine ⟨⟨root', inside, ref, ?_, trace, ?_, fits'⟩, keptFits⟩
  · rw [places] at existsAt ⊢
    refine List.all_eq_true.mpr fun q hq => ?_
    rcases RowKept.edit_of_advance x.advance with same | ⟨_, edit, _⟩
    · rw [← same]
      exact List.all_eq_true.mp existsAt q hq
    · refine edit.existsAt (RowKept.protect fun cover => ?_) (List.all_eq_true.mp existsAt q hq)
      rw [apart read (frozen q hq)] at cover
      cases cover
  · rw [eq] at root' fits'
    exact RowLastBinding.holderTyped_frozen (fun _ => rfl) root' frozen fits'

theorem rowFrozenKept : RowFrozenKept := fun _ _ _ _ _ d x h held _ survives free before safe =>
  (frozen_step d x h held survives free before safe).1

end Kernel
