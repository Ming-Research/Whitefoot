import Whitefoot.OwnProofs.Narrowing
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.RowKeySets
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.RowTailSelections
import Whitefoot.OwnProofs.WriteSource
import Whitefoot.OwnProofs.WrittenUnfrozen

/-!
# Part L4, block D. What a callee may write covers no key set of an argument [PRE-1, EFF-5]

A call substitutes each `writes` entry of its callee's row at its arguments
and compares every place so written with each key set a reference argument
depends on (`argSetsApart`). At the boundary before the call's event, a key
set of an argument is one of two:

* an argument's of the calling activation. It lies outside that activation and
  apart from every place the activation's own `writes` entries select
  (`entryKeysApart`). A place the call writes is under one of those entries, in
  a binding of the activation, or in the state one of its statements opened
  (`WriteSource.location_source`), which holds no key set of an argument
  (`atomicSelectors`).
* one a dependency of the analysis selects. The call's judgment of the two
  locations then holds of the two places (`RowComparison.compare`).

`argument_missed` states this for one argument and one written place. Of a
self-tail call it gives what the argument temporaries hold
(`tail_keys_apart`), and `RowDone.calleeKeysApart` gives what an ordinary
call passes to its callee.
-/

namespace Kernel.KeySetCalls

open Joins RowShares RowKeySets

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {G : TargetMap}

/-- A place written at a location the row covers for a write misses each key
set of an argument of the activation. -/
theorem entry_missed (apart : entryKeysApart d.m.store d.b d.f.act)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) {l : Loc Ty}
    (under : underRow d.context.tc d.context.proves d.b.row true l = true) (named : l.stateIn d.b) {q : Place}
    (stored : l.stored d.R.tc (d.R.val d.m d.f) d.store d.f.act q = true)
    {z : Place} (entry : EntryKey d.m.store d.b d.f.act z) : q.covers z = false := by
  obtain ⟨outside, rows⟩ := apart z entry
  cases hit : q.covers z with
  | false => rfl
  | true =>
    exfalso
    have root : z.root = q.root := (ov_covers_iff.mp hit).1
    rcases WriteSource.location_source d.toRowRun under stored
        (fun name _ => (d.comparisonAt d.finalBoundary).2 name) with
      ⟨e, he, cat, w, hw, covers⟩ | ⟨x, _, own⟩ | ⟨x, o, known, inState, ks, bound⟩
    · have miss := rows e he cat w hw
      rw [ov_covers_trans covers hit] at miss
      cases miss
    · simp [outsideAct, root.trans own] at outside
    · have binder := named x known
      have start := WriteSource.binder_start d.toRowRun binder (fun p g mem => noBegin _ mem _ _ _ rfl)
        d.finalBoundary bound
      obtain ⟨param, hparam, held, get, mem⟩ := entry
      have sources := (d.toRowWhole.outside_state d.reached).2
      simp only [atomicSelectors, Bool.and_eq_true] at sources
      have ok := List.all_eq_true.mp sources.2 param hparam
      rw [get] at ok
      have each := List.all_eq_true.mp (show held.selectors.all _ = true from ok) z mem
      simp only [root.trans inState, Bool.and_eq_true] at each
      have opened := each.2
      unfold Body.stateApart at opened
      have no := List.all_eq_true.mp opened x binder
      simp [start] at no

/-- A place under a location an event names misses each key set that a
location judged apart from it selects. -/
theorem dependency_missed {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) {p : RPlace Ty} (place : p ∈ e.places)
    {l : Loc Ty} (hl : l ∈ resolve (d.captures pre).input p) {y : Sel}
    (left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l y) {q : Place} (hq : q ∈ y.places)
    (nf : q.root.isFrozen = false) {z : Place} {r : Loc Ty} (selects : RowKeySets.Selects d.toRowContext G s z r)
    (test : overlapsLoc d.R.tc d.context.proves l r = false) : q.covers z = false := by
  obtain ⟨_, w, vals, reads⟩ := selects
  obtain ⟨facts, roots⟩ := d.comparisonAt cut
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  have mem : e ∈ d.node.evs := by rw [events]; simp
  have factsAt : RowComparison.Facts d.R.tc d.context.proves w d.m.store s d.f.act :=
    ⟨facts.cells, facts.held, RowKeyEdits.answers_under d.toRowContext vals, fun _ _ _ _ ha hx hy =>
      RowComparison.compared (RowKeyEdits.comparisons_under d.toRowContext w s (StatesApart.at_boundary d.toRowContext cut)) ha
        (hx.comparedAt roots) (hy.comparedAt roots)⟩
  have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp)
    (SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e mem) place) _ hl
  have beside := (RowComparison.compare factsAt (RowKeyEdits.selected_plain plain vals z left)
    (RowComparison.selected (RowKeyEdits.reads_selects (KeySets.reads_iff.mp reads)))).2.2 test
  exact ov_unfrozen nf ((RowComparison.noPrefix beside).1 q hq z (List.mem_singleton_self _))

/-- Each key set and handle a reference argument of a call would record at the
boundary before the call lies in a frozen value, is an argument's of the
activation, or is selected by a location the argument stands on. -/
theorem argument_keyed
    (shared : frameShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) {pre post : List (Ev Ty)} {e : Ev Ty}
    {s : Store} {prior : List RowEvent} (events : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    {a : RPlace Ty} (passed : a ∈ e.refArgs) (direct : ∀ x, a.root ≠ .refParam x)
    (nd : .deref ∉ (writtenSteps d.context a).2) {rt : Root → Option Ty}
    (agree : ∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames s r) {x : Sel}
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) s s rt d.f.act [] a = some x)
    {z : Place} (key : z ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) s d.f.act a) :
    Depends d.toRowContext G s (supportsOf (d.captures pre).input a) z := by
  have mem : e ∈ d.node.evs := by rw [events]; simp
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨ready, parts⟩ := FirstEvent.ref_ready (RowBinding.event_clean (d := d.toRowContext) events) passed
  have place : a ∈ e.places := by
    cases e with
    | call | update =>
      obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp passed
      cases y with
      | own => cases eq
      | ref =>
        cases eq
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
    | _ => cases passed
  rcases List.mem_append.mp key with own | cross
  · rcases StateLanding.pathSel_cases nd own with ⟨r, hh, ⟨keys, look, _⟩ | ⟨_, held, stored, hk⟩⟩ | ⟨x, root, _⟩
    · cases look
    · obtain ⟨g, found, valid⟩ := ready.1 r hh
      have name : g.name = r := by simpa using List.find?_some found
      rcases (boundaries_keyed d.toRowContext shared noBegin pre s prior cut g (List.mem_of_find?_eq_some found) valid
        held (by rw [name]; exact stored)).1 z hk with frozen | entry | ⟨k, hk, selects⟩
      · exact Or.inl frozen
      · exact Or.inr (Or.inl entry)
      · exact Or.inr (Or.inr ⟨k, supports_through hh found hk, selects⟩)
    · exact absurd root (direct x)
  · have good := RowEdit.prefix_good (d := d.toRowRun) hp
    have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp)
      (SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e mem) place)
    obtain ⟨l, hl, k, hk, reads, _⟩ := FrozenBindings.crossed_location (c := d.context) (entry := s) (refs := [])
      (rt := d.R.rootTy d.st.frames s) good (d.sharedAtBoundary RowShares.rowBoundaryWitnesses shared.1 cut)
      (RowBinding.boundary_ranges cut) agree ready nd (fun _ _ => rfl) (fun _ _ _ _ _ => .inl rfl) fresh
      (good.resolve_placed (c := d.context) (by simpa using nd) trivial (ready.placed parts))
      (fun l hl b id ss cr eq => by
        have at' := plain l hl
        rw [eq] at at'
        exact at'.2.1) cross
    refine Or.inr (Or.inr ⟨k, List.mem_append_right _
      (List.mem_filterMap.mpr ⟨l, List.mem_append_left _ hl, hk⟩), fun n root => ?_,
      d.R.val d.m d.f, KeyVals.refl _, KeySets.reads_iff.mpr reads⟩)
    exact resolved_state (d := d.toRowContext) hp (RowTail.place_not_state d.toRowRun mem place) hl n
      ((Loc.handle_root hk).symm.trans root)

/-- A place a `writes` entry of the callee's row selects at a call covers no
key set or handle a reference argument of the call brings with it, as the
boundary before the call gives them, where it covers none of the activation's
own arguments' (`clear`). -/
theorem argument_missed
    (shared : frameShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) {pre post : List (Ev Ty)} {e : Ev Ty}
    {s : Store} {prior : List RowEvent} (events : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    {a p : RPlace Ty} (passed : a ∈ e.refArgs) (direct : ∀ x, a.root ≠ .refParam x)
    (nd : .deref ∉ (writtenSteps d.context a).2) {rt : Root → Option Ty}
    (agree : ∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames s r) {x : Sel}
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) s s rt d.f.act [] a = some x)
    {sub : List (Nat × RowCat × RPlace Ty)} {ws : List (RPlace Ty)}
    (called : e.calledRow d.R.prog = some (sub, ws)) {i : Nat} (writes : (i, RowCat.writes, p) ∈ sub)
    {l : Loc Ty} (hl : l ∈ resolve (d.captures pre).input p) {y : Sel}
    (left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l y) {q : Place} (hq : q ∈ y.places)
    (nf : q.root.isFrozen = false) (clear : ∀ z, EntryKey d.m.store d.b d.f.act z → q.covers z = false)
    {z : Place} (key : z ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) s d.f.act a) : q.covers z = false := by
  rcases argument_keyed shared noBegin events cut passed direct nd agree fresh key with
    frozen | entry | ⟨k, dep, selects⟩
  · cases hit : q.covers z with
    | false => rfl
    | true =>
      rw [(ov_covers_iff.mp hit).1, nf] at frozen
      cases frozen
  · exact clear z entry
  have mem : e ∈ d.node.evs := by rw [events]; simp
  obtain ⟨_, _, _, _, _, _, recorded, compared, _⟩ := d.reached.1
  have place : p ∈ e.places := by
    have named := writes_of_rows recorded (List.mem_of_getElem? d.body) (List.mem_of_getElem? d.atNode) mem
      called writes
    cases e with
    | call =>
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp called
      cases eq
      exact List.mem_append_left _ named
    | update =>
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp called
      cases eq
      exact List.mem_append_left _ (List.mem_cons_of_mem _ named)
    | _ => cases called
  have stEq := (d.toRowRun.capturePositions pre).2.2.1
  have hl' := hl
  rw [stEq] at hl' dep
  unfold refArgsApart at compared
  have check := RowOwners.evs_check _ compared d.body d.atNode (Realized.ins_of_stateAt d.body d.state) events
  simp only [called, Bool.and_eq_true] at check
  have sets := check.1.1
  unfold argSetsApart at sets
  simp only [List.all_eq_true] at sets
  have test := sets a passed k dep p
    (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(i, .writes, p), writes, by simp⟩)) l hl'
  exact dependency_missed events cut place hl left hq nf selects ((Bool.not_eq_true' _).mp test)

/-- A typed reference argument starts at no parameter of the body. -/
theorem typed_direct {b : Body Ty} {p : RPlace Ty} (typed : argumentReferentTyped b p = true) :
    ∀ x, p.root ≠ .refParam x := by
  intro x root
  obtain ⟨r, steps⟩ := p
  cases root
  cases steps <;> simp [argumentReferentTyped] at typed

/-- An ordinary row writes no entry binding of its activation. -/
theorem entries_same (d : RowDone C P Ty) : ∀ n,
    d.store.root? (.binding d.f.act (entryName n)) = d.m.store.root? (.binding d.f.act (entryName n)) :=
  d.toRowRun.boundary_invariant
    (Q := fun v => ∀ name, v.root? (.binding d.f.act (entryName name)) =
      d.m.store.root? (.binding d.f.act (entryName name)))
    (fun _ => rfl) (fun x before name => (RowPrefixReferencesProof.entry_binding d.toRowContext x name).trans (before name))
    d.finalBoundary

/-- `typed_direct` of a call's typed arguments. -/
theorem argument_direct {tc : TypeCells Ty} {b cb : Body Ty} {args : List (Arg Ty)}
    (typed : argsTyped tc b cb args 0 = true) {i : Nat} {p : RPlace Ty} (actual : args[i]? = some (.ref p))
    {x : String} {t : Ty} (param : cb.params[i]? = some (x, t, .ref)) : ∀ y, p.root ≠ .refParam y := by
  simp only [argsTyped, Bool.and_eq_true, Nat.add_zero] at typed
  have one := List.all_eq_true.mp typed.2 i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp actual).1)
  simp only [actual, param, Bool.and_eq_true] at one
  exact typed_direct one.1.1.1.1

/-- What a row that ends in a self-tail call leaves in the argument
temporaries: the places the next activation may write through them cover no key
set of an argument. -/
theorem tail_keys_apart (d : RowDone C P Ty) (tail : d.node.evs.any Ev.isTailCall = true) :
    argumentKeysApart d.store d.b d.f.act := by
  obtain ⟨⟨st0, args⟩, ta⟩ := StateLanding.tail_some d.context d.node.evs d.input tail
  obtain ⟨pre, fn, writes, dest, post, events, _⟩ := StateLanding.tail_at d.context d.node.evs d.input ta
  have mem : Ev.call fn args writes dest true ∈ d.node.evs := by rw [events]; simp
  obtain ⟨self, typed⟩ := StateLanding.call_typed d.toRowWhole mem
  subst self
  have noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    intro e he n p guard eq
    subst eq
    rw [d.toRowRun.atomic_only he] at mem
    simp at mem
  obtain ⟨s, prior, cut⟩ := (rowPrefixPositions C P Ty d).1 pre ⟨_, events.symm⟩
  obtain ⟨G, shared⟩ := d.shared
  have targets := d.sharedAtBoundary RowShares.rowBoundaryWitnesses shared.1 cut
  have good := RowEdit.prefix_good (d := d.toRowRun) cut.1
  obtain ⟨_, selected⟩ := rowTailSelections C P Ty d pre d.fn args writes dest post s prior events cut
  have called : (Ev.call d.fn args writes dest true).calledRow d.R.prog = some (substRow d.b args 0, writes) := by
    simp [Ev.calledRow, d.body]
  intro z key e he cat j u declared q hq
  obtain ⟨p, w, sel, operand, stored, holds, formed, nd', valid', _, _, _, _, _, _, _, _, stop, held, _⟩ :=
    selected j _ u declared
  rw [stored] at hq
  -- What the next activation may write lies under what this one may.
  obtain ⟨r, hr, wr, y, hy, cover⟩ : ∃ r ∈ d.b.row, r.cat = .writes ∧
      ∃ y ∈ heldRowPlaces r.path (d.m.store.root? (.binding d.f.act (entryName r.path.param))),
        y.covers q = true := by
    obtain ⟨ts, places⟩ : ∃ ts, w.targets = some ts := by
      cases w with
      | owned => cases holds
      | ref => exact ⟨_, rfl⟩
      | range => exact ⟨_, rfl⟩
    exact CallScope.prepared_under d.toRowWhole he cat declared places stored
      (RowPrefixReferencesProof.temporary_recorded (d := d.toRowContext) d.savedSelections d.stepChecks.1 events operand
        ta (Creation.argument_name j) stop held places) hq
  have nf : q.root.isFrozen = false := by
    rw [ov_frozen_covers cover]
    exact d.toRowContext.entry_unfrozen hr wr hy
  have clear : ∀ z, EntryKey d.m.store d.b d.f.act z → q.covers z = false := by
    intro z entry
    have miss := (shared.2.2 z entry).2 r hr wr y hy
    cases hit : q.covers z with
    | false => rfl
    | true =>
      rw [ov_covers_trans cover hit] at miss
      cases miss
  obtain ⟨sibs, located⟩ := RowComparison.operand (c := d.context) (p := p) good targets
    (RowBinding.boundary_ranges cut) nd' valid' formed
  obtain ⟨l, hl, base⟩ := located ((RowComparison.row_side holds sibs hq).symm.trans nf)
  change q ∈ ((rowSels e.path.steps w.sel?).map Sel.places).getD [] at hq
  rw [holds] at hq
  cases below : rowSels e.path.steps (some sel) with
  | none => simp [below] at hq
  | some end' =>
    have left := base.extend (s := e.path.steps.map RowStep.toStepR) (by
      intro mem
      obtain ⟨step, _, eq⟩ := List.mem_map.mp mem
      cases step <;> cases eq) ((RowComparison.stepsFrom_row _ _ _ _ _).trans (rowReach_of_sels below))
    have within : l.extend (e.path.steps.map RowStep.toStepR) ∈ resolve (d.captures pre).input (e.path.subst p) := by
      rw [RowComparison.resolve_row_subst]
      exact List.mem_map_of_mem hl
    have written : (j, RowCat.writes, e.path.subst p) ∈ substRow d.b args 0 :=
      cat ▸ substRow_mem (off := 0) operand declared he rfl
    have inside : q ∈ end'.places := by simpa [below] using hq
    rcases key with ⟨x, hx, v, get, hz⟩ | ⟨i, x, t, v, param, root, hz⟩
    · exact clear z ⟨x, hx, v, (entries_same d _).symm.trans get, hz⟩
    · obtain ⟨a, v', _, actual, root', _, _, nd, _, _, now, _, _, _, _, _, _, _, _, keys, fresh, types⟩ :=
        selected i x t param
      obtain rfl : v' = v := Option.some.inj (root'.symm.trans root)
      exact argument_missed shared noBegin events cut
        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? actual, rfl⟩) (argument_direct typed actual param) nd
        (fun r nf => (d.typesIn_of nf).trans (congrFun types r)) fresh called written within left inside nf clear
        (keys z hz)

end

end Kernel.KeySetCalls
