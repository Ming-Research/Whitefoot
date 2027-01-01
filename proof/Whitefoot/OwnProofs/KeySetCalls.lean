module

public import Whitefoot.OwnProofs.Narrowing
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.RowKeySets
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.WriteSource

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

`argument_missed` states this for one argument and one written place, and
`RowDone.calleeKeysApart` gives what a call passes to its callee.
-/

@[expose] public section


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
      have start := WriteSource.binder_start d.toRowRun binder (fun _ p g mem => noBegin _ mem _ _ _ rfl)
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
    {z : Place} {r : Loc Ty} (selects : RowKeySets.Selects d.toRowContext.toInput G s z r)
    (test : overlapsLoc d.R.tc d.context.proves l r = false) : q.covers z = false := by
  obtain ⟨_, w, vals, reads⟩ := selects
  obtain ⟨facts, roots⟩ := d.comparisonAt cut
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  have mem : e ∈ d.node.evs := by rw [events]; simp
  have factsAt : RowComparison.Facts d.R.tc d.context.proves w d.m.store s d.f.act :=
    ⟨facts.cells, facts.held, RowKeyEdits.answers_under d.toRowContext.toInput vals, fun _ _ _ _ ha hx hy =>
      RowComparison.compared (RowKeyEdits.comparisons_under d.toRowContext.toInput w s (StatesApart.at_boundary d.toRowContext.toInput cut)) ha
        (hx.comparedAt roots) (hy.comparedAt roots)⟩
  have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp)
    (SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e mem) place) _ hl
  have beside := (RowComparison.compare factsAt (RowKeyEdits.selected_plain plain vals z left)
    (RowComparison.selected (RowKeyEdits.reads_selects (KeySets.reads_iff.mp reads)))).2.2 test
  exact (RowComparison.noPrefix beside).1 q hq z (List.mem_singleton_self _)

/-- A place a `writes` entry of the callee's row selects at a call covers no
key set a reference argument of the call brings with it, read in a store that
holds each reference variable as the boundary before the call does, where it
covers none of the activation's own arguments' (`clear`). -/
theorem argument_missed
    (shared : frameShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) {pre post : List (Ev Ty)} {e : Ev Ty}
    {s : Store} {prior : List RowEvent} (events : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    {a p : RPlace Ty} (passed : a ∈ e.refArgs) (direct : ∀ x, a.root ≠ .refParam x)
    (nd : .deref ∉ (writtenSteps d.context a).2)
    (valid : (holderOf d.context a).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {final : Store} (kept : ∀ r, d.b.isRef r = true → ∀ held, final.root? (.binding d.f.act r) = some held →
      held.sel? ≠ none → s.root? (.binding d.f.act r) = some held)
    {sub : List (Nat × RowCat × RPlace Ty)} {ws : List (RPlace Ty)}
    (called : e.calledRow d.R.prog = some (sub, ws)) {i : Nat} (writes : (i, RowCat.writes, p) ∈ sub)
    {l : Loc Ty} (hl : l ∈ resolve (d.captures pre).input p) {y : Sel}
    (left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l y) {q : Place} (hq : q ∈ y.places)
    (clear : ∀ z, EntryKey d.m.store d.b d.f.act z → q.covers z = false)
    {z : Place} (key : z ∈ pathSelectors final d.f.act (fun _ => none) a) : q.covers z = false := by
  rcases StateLanding.pathSel_cases nd key with ⟨r, hh, ⟨keys, look, _⟩ | ⟨_, held, get, hk⟩⟩ | ⟨x, root, _⟩
  · cases look
  · have mem : e ∈ d.node.evs := by rw [events]; simp
    have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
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
    rw [hh] at valid
    obtain ⟨g, found, ok⟩ := StateLanding.found_valid valid
    have name : g.name = r := by simpa using List.find?_some found
    obtain ⟨_, _, isRef⟩ := RowBinding.holder_shape hh
    have ref : held.sel? ≠ none := by
      intro none
      cases held with
      | owned => cases hk
      | ref => cases none
      | range => cases none
    have stored : s.root? (.binding d.f.act g.name) = some held := by
      rw [name]
      exact kept r isRef held get ref
    have stEq := (d.toRowRun.capturePositions pre).2.2.1
    have hl' := hl
    rw [stEq] at hl'
    rcases boundaries_keyed d.toRowContext.toInput shared noBegin pre s prior cut g (List.mem_of_find?_eq_some found) ok held stored z hk
      with entry | selected
    · exact clear z entry
    · obtain ⟨k, dep, selects⟩ := StateLanding.hasSet_deps hh found selected
      unfold refArgsApart at compared
      have check := RowOwners.evs_check _ compared d.body d.atNode
        (Realized.ins_of_stateAt d.body d.state) events
      simp only [called, Bool.and_eq_true] at check
      have sets := check.1.1
      unfold argSetsApart at sets
      simp only [List.all_eq_true] at sets
      rw [stEq] at dep
      have test := sets a passed k (List.mem_append_left _ dep) p
        (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(i, .writes, p), writes, by simp⟩)) l hl'
      exact dependency_missed events cut place hl left hq selects ((Bool.not_eq_true' _).mp test)
  · exact absurd root (direct x)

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
    (fun _ => rfl) (fun x before name => (RowPrefixReferencesProof.entry_binding d.toRowContext.toInput x name).trans (before name))
    d.finalBoundary


end

end Kernel.KeySetCalls
