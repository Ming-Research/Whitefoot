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

omit [DecidableEq Ty] in
/-- Each possible target depends on the written set and on every
selector inherited from its path. Both use the same capture slot. -/
private theorem selection_dep {c : Ctx Ty} {val : Valuation} {s : Store} {act : ActId}
    {st : AState Ty} {p keys : RPlace Ty} {q : Place} {l r : Loc Ty}
    (sel : StateLanding.DirectSet c val s act p keys q) (target : l ∈ resolve st p)
    (key : r ∈ resolve st keys ++ (dependenciesOf st keys).map (·.selector)) :
    SelectionDep.mk l r ∈ argumentDependencies c.body st p := by
  obtain ⟨n, sp, last, slot⟩ := sel.slot
  unfold argumentDependencies
  apply List.mem_append_right
  simp only [last, slot, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold selectionDependencies
  exact List.mem_flatMap.mpr ⟨l, target, List.mem_map.mpr ⟨r, key, rfl⟩⟩

/-- A selector is either the set read at the argument or one inherited
through a valid reference. In the second case retain the association with
this argument, including selectors inherited from the set operand. -/
theorem selector_source {c : Ctx Ty} {val : Valuation} {s : Store} {act : ActId}
    {st : AState Ty} {args : List (Arg Ty)} {p : RPlace Ty} {ks : List Place} {q : Place}
    (clean : (RowEditEvents.argsFrom c args st []).2 = []) (mem : Arg.ref p ∈ args)
    (ok : some ks = argumentSelectors c val s act p) (key : q ∈ ks)
    (direct : ∀ x, p.root ≠ .refParam x) (nd : .deref ∉ (writtenSteps c p).2)
    (valid : (holderOf c p).all (fun r =>
      (st.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {l : Loc Ty} (target : l ∈ resolve st p) :
    (∃ keys, StateLanding.DirectSet c val s act p keys q) ∨
    ∃ g ∈ st.holders, g.invalid = none ∧ c.body.isRef g.name = true ∧
      (∃ held, s.root? (.binding act g.name) = some held ∧ q ∈ held.selectors) ∧
      ∀ P : Loc Ty → Prop, HasSet P g.dependencies → HasSet P (argumentDependencies c.body st p) := by
  have source : ∃ a, q ∈ pathSelectors s act (fun _ => none) a ∧
      (∀ x, a.root ≠ .refParam x) ∧ .deref ∉ (writtenSteps c a).2 ∧
      (holderOf c a).all (fun r => (st.holders.find? (·.name == r)).any (·.invalid.isNone)) = true ∧
      (∀ P : Loc Ty → Prop, HasSet P (dependenciesOf st a) → HasSet P (argumentDependencies c.body st p)) ∨
      (∃ keys, StateLanding.DirectSet c val s act p keys q) := by
    have base : ∀ P : Loc Ty → Prop, HasSet P (dependenciesOf st p) → HasSet P (argumentDependencies c.body st p) := by
      rintro P ⟨k, hk, h⟩
      exact ⟨k, List.mem_append_left _ hk, h⟩
    rcases StateLanding.selector_cases ok with rfl | ⟨keys, set, sel, rfl⟩
    · exact ⟨p, .inl ⟨key, direct, nd, valid, base⟩⟩
    rcases List.mem_append.mp key with prev | own
    · rcases List.mem_append.mp prev with via | via
      · exact ⟨p, .inl ⟨via, direct, nd, valid, base⟩⟩
      refine ⟨keys, .inl ⟨via, sel.direct, sel.nd, StateLanding.direct_valid clean mem sel, ?_⟩⟩
      rintro P ⟨k, hk, h⟩
      exact ⟨⟨l, k.selector⟩, selection_dep sel target
        (List.mem_append_right _ (List.mem_map_of_mem hk)), h⟩
    · obtain rfl := List.mem_singleton.mp own
      exact ⟨p, .inr ⟨keys, sel⟩⟩
  obtain ⟨a, src⟩ := source
  rcases src with ⟨via, plain, steps, live, lift⟩ | own
  · rcases StateLanding.pathSel_cases steps via with ⟨r, hh, ⟨_, look, _⟩ | ⟨_, held, get, hq⟩⟩ | ⟨x, root, _⟩
    · cases look
    · rw [hh] at live
      obtain ⟨g, found, hv⟩ := StateLanding.found_valid live
      have name : g.name = r := by simpa using List.find?_some found
      refine .inr ⟨g, List.mem_of_find?_eq_some found, hv, ?_, ⟨held, by rw [name]; exact get, hq⟩,
        fun P has => lift P (StateLanding.hasSet_deps hh found has)⟩
      rw [name]
      obtain ⟨_, _, ref⟩ := RowBinding.holder_shape hh
      exact ref
    · exact absurd root (plain x)
  · exact .inl own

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
    {args : List (Arg Ty)} (clean : (RowEditEvents.argsFrom d.context args (d.captures pre).input []).2 = [])
    (member : Arg.ref a ∈ args) {target : Loc Ty} (resolved : target ∈ resolve (d.captures pre).input a)
    {ks : List Place} (ok : some ks = argumentSelectors d.context (d.R.val d.m d.f) final d.f.act a)
    {z : Place} (key : z ∈ ks)
    (replay : ∀ keys, StateLanding.DirectSet d.context (d.R.val d.m d.f) final d.f.act a keys z →
      resolveFormation d.context (d.R.val d.m d.f) s d.f.act [] keys = some (.one z))
    (targets : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s)
      d.b d.f.act G (d.captures pre).input = true) : q.covers z = false := by
    have mem : e ∈ d.node.evs := by rw [events]; simp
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
    have stEq := (d.toRowRun.capturePositions pre).2.2.1
    have apart (k : SelectionDep Ty) (dep : k ∈ argumentDependencies d.b (d.captures pre).input a) :
        overlapsLoc d.R.tc d.context.proves l k.selector = false := by
      have hl' := hl
      rw [stEq] at hl' dep
      unfold refArgsApart at compared
      have check := RowOwners.evs_check _ compared d.body d.atNode
        (Realized.ins_of_stateAt d.body d.state) events
      simp only [called, Bool.and_eq_true] at check
      have sets := check.1.1
      unfold argSetsApart at sets
      simp only [List.all_eq_true] at sets
      have test := sets a passed k dep p
        (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(i, .writes, p), writes, by simp⟩)) l hl'
      exact (Bool.not_eq_true' _).mp test
    rcases selector_source clean member ok key direct nd valid resolved with
        ⟨keys, sel⟩ | ⟨g, hg, live, isRef, ⟨held, get, hk⟩, lift⟩
    · obtain ⟨r, hr, right⟩ := RowComparison.operand (c := d.context)
        (RowEdit.prefix_good (d := d.toRowRun) hp) targets sel.nd
        (StateLanding.direct_valid clean member sel) (replay keys sel)
      have dep := selection_dep sel resolved (List.mem_append_left _ hr)
      have clear := (RowComparison.compare (d.comparisonAt cut).1 left right).2.2 (apart _ dep)
      exact (RowComparison.noPrefix clear).1 q hq z (List.mem_singleton_self _)
    · have ref : held.sel? ≠ none := by
        intro none
        cases held with
        | owned => cases hk
        | ref => cases none
        | range => cases none
      have stored := kept g.name isRef held get ref
      rcases boundaries_keyed d.toRowContext.toInput shared noBegin pre s prior cut g hg live held stored z hk
        with entry | selected
      · exact clear z entry
      · obtain ⟨k, dep, selects⟩ := lift _ selected
        exact dependency_missed events cut place hl left hq selects (apart k dep)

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
