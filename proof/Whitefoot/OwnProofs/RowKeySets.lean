import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.RowInvalidation
import Whitefoot.OwnProofs.RowOuterEntry
import Whitefoot.OwnProofs.RowKeyEdits

/-!
# Part L4, block D. A write covers no key set of a surviving reference [PRE-1, REF-2, EFF-5]

The key sets a reference depends on are the run's own: a binding records the
places of the sets it was selected by. The analysis holds locations of them
(`Holder.dependencies`). `keysShared` relates the two on entry to a row, and
this file carries the relation across the row (`Keyed`):

* an event other than a begin leaves the reference of a holder it does not
  bind, and each location that selected a key set selects it after the event
  (`RowKeyEdits.event_keeps`);
* a holder an event binds records the key sets its place inherits, through a
  reference variable (the relation before the event) or a parameter (an
  argument's key set), and for an entries formation those its selecting set
  inherits and the set itself, which a location of the set's written place
  selects (`selecting_key`). The analysis adds those locations to the
  holder's.

At an access that writes, a key set of a surviving reference is therefore an
argument's, which the call that began the activation compared with every
place the activation may write (`entryKeysApart`), or is selected by a
location the judgment tested at this access (`RowKeyEdits.access_keeps`). An
event that binds references writes whole bindings, which hold no key set.
-/

namespace Kernel.RowKeySets

open Joins RowShares KeySets

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Whether location `l` selects the key set `q` in store `s`, from a root a
body can name. -/
def Selects (d : RowContext C P Ty) (G : TargetMap) (s : Store) (q : Place) (l : Loc Ty) : Prop :=
  l.stateIn d.b ∧ KeyAt d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.f.act G q l

/-- Whether the key set `q` is an argument's, or one of the dependencies `ks`
selects it in store `s`. -/
def Depends (d : RowContext C P Ty) (G : TargetMap) (s : Store) (ks : List (SelectionDep Ty)) (q : Place) : Prop :=
  EntryKey d.m.store d.b d.f.act q ∨ HasSet (Selects d G s q) ks

/-- `keysShared` at a store of the row, with the arguments' key sets as the
row found them. -/
def Keyed (d : RowContext C P Ty) (G : TargetMap) (s : Store) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ held, s.root? (.binding d.f.act h.name) = some held →
    ∀ q ∈ held.selectors, Depends d G s h.dependencies q

variable {d : RowContext C P Ty} {G : TargetMap}

/-! ## What a carried reference holds -/

/-- An event other than a begin keeps the witness of a holder it carries, so
the holder's binding holds one reference throughout. -/
theorem witness_kept {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent} {h : Holder Ty}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input) (hc : Carried d pre e h)
    (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) {w : RowSelection Ty} (hw : WitnessIn d G s h w) :
    ∀ n, n ≤ (evAccesses d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + n) = some t → WitnessIn d G t h w := by
  have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary
  have total : (d.captures pre).accesses + (evAccesses d.context (d.captures pre).input pre.length e).length ≤
      (RowEvent.accesses d.events).length := by
    obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
    rw [d.toRowRun.access_count, events, splitAt (e :: post), hi, hn, List.length_append]
    simp only [nodeAccessesFrom, List.length_append]
    omega
  intro n
  induction n with
  | zero =>
    intro _ t ht
    rw [Nat.add_zero] at ht
    obtain rfl : t = s := Option.some.inj (ht.symm.trans prefixFacts.2.2.2.1)
    exact hw
  | succ n ih =>
    intro le t ht
    have lt : n < (evAccesses d.context (d.captures pre).input pre.length e).length := by omega
    obtain ⟨x, hx⟩ := d.toRowRun.access_at ((d.captures pre).accesses + n) (by omega)
    have before : d.snapshot ((d.captures pre).accesses + n) = some x.before := by
      rw [← hx]
      exact x.path.storeBefore
    have next := x.snapshot_after
    rw [hx] at next
    rw [← Nat.add_assoc] at ht
    obtain rfl : t = x.after := Option.some.inj (ht.symm.trans next)
    have old := ih (by omega) x.before before
    by_cases read : x.access.kind = .read
    · rw [x.advance.read_store read]
      exact old
    obtain ⟨left, sa, right, split, len⟩ := split_at _ n lt
    have count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length := by
      rw [hx, len]
    have carried : ∀ h, Passes d pre e left.length h → ∃ w, WitnessIn d G x.before h w := by
      rw [len]
      exact walk (begin_obligations d G) events boundary atBoundary n (by omega) x.before before
    exact (access_edit events boundary atBoundary split count carried (passes_of_carried events hc _) old read
      notBegin).2

/-! ## The parameters a place names -/

/-- A slot path rooted at a reference parameter's target names a parameter. -/
theorem slot_param {p : RPlace Ty} (slot : slotRootTyped d.b p = true) {z : String}
    (root : p.root = .refParam z) : ∃ x ∈ d.b.params, x.1 = z := by
  simp only [slotRootTyped, root, Bool.and_eq_true, beq_iff_eq] at slot
  obtain ⟨x, found, _⟩ := Option.map_eq_some_iff.mp slot.2
  exact ⟨x, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- A selecting set read below a reference parameter's target is under an
entry of the row, and a row's entries name parameters [EFF-1, EFF-2]. -/
theorem keys_param {pre post : List (Ev Ty)} {y : String} {m keys : RPlace Ty} {i : Sym}
    (events : d.node.evs = pre ++ .formEntries y m keys i :: post) {z : String}
    (root : keys.root = .refParam z) : ∃ x ∈ d.b.params, x.1 = z := by
  have under := nodeAccessesUnderRow d.toRowRun.nodeAtRow d.reached.1.2.2.2.2.2.1
  have mem : (⟨.read, resolve (d.captures pre).input keys, false, some keys⟩ : SAccess Ty) ∈
      nodeAccesses d.context d.input d.node.evs := by
    obtain ⟨_, _, _, splitAt⟩ := d.capturePositions pre
    rw [events, splitAt]
    refine List.mem_append_right _ ?_
    simp [nodeAccessesFrom, evAccesses]
  have here := List.all_eq_true.mp (List.all_eq_true.mp under _ mem)
  have direct : Loc.path keys ∈ resolve (d.captures pre).input keys := by
    unfold resolve
    simp [root]
  have ok := here _ direct
  unfold underRow at ok
  have hr : (Loc.path keys).root = .refParam z := root
  rw [hr] at ok
  obtain ⟨entry, he, covers⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [entryCovers, Bool.and_eq_true, beq_iff_eq] at covers
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b (List.mem_of_getElem? d.body)) entry he
  obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  exact ⟨x, hx, eq.1.trans covers.1.1.1⟩

/-- A typed place rooted at a binding names a declared one. -/
theorem typed_user {p : RPlace Ty} {t : Ty} (typed : d.b.placeTy d.R.tc p = some t) {x : String}
    (root : p.root = .binding x) : machineName x = false := by
  unfold Body.placeTy at typed
  simp only [root] at typed
  cases hd : d.b.decl? x with
  | none => simp [hd] at typed
  | some m => exact RowTail.decl_not_machine d.toRowRun hd

/-! ## The key sets a place inherits, and the selecting set itself -/

/-- Each key set a place inherits at an event boundary is an argument's or is
selected by a dependency of the place. -/
theorem inherited {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input) (keyed : Keyed d G s (d.captures pre).input)
    {name : String} (bound : name ∈ e.boundRefs) {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2)
    (valid : ∀ r, holderOf d.context p = some r →
      ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧ g.invalid = none)
    (param : ∀ z, p.root = .refParam z → ∃ x ∈ d.b.params, x.1 = z) {q : Place}
    (hq : q ∈ pathSelectors s d.f.act
      (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p) :
    Depends d G s (dependenciesOf (d.captures pre).input p) q := by
  rcases StateLanding.pathSel_cases nd hq with ⟨r, hr, source⟩ | ⟨z, root, held, get, mem⟩
  · obtain ⟨g, found, ok⟩ := valid r hr
    have named : g.name = r := by simpa using List.find?_some found
    have gm := List.mem_of_find?_eq_some found
    obtain ⟨w, hw⟩ := atBoundary g gm ok
    have own := hw.1.1
    rw [named] at own
    have mem : q ∈ w.held.selectors := by
      rcases source with ⟨keys, newest, mem⟩ | ⟨_, held, other, mem⟩
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp newest
        rw [RowFormedStep.captured_selectors d _ pre rfl boundary hb own hw.1.2.1]
        exact mem
      · rw [own] at other
        rw [Option.some.inj other]
        exact mem
    exact (keyed g gm ok w.held hw.1.1 q mem).imp id (StateLanding.hasSet_deps hr found)
  · obtain ⟨ts, ht⟩ := StateLanding.targets_of_selector mem
    obtain ⟨x, hx, eq⟩ := param z root
    have source : name ∈ d.node.evs.flatMap Ev.boundRefs :=
      List.mem_flatMap.mpr ⟨e, by rw [events]; simp, bound⟩
    exact .inl ⟨x, hx, held, by rw [eq]; exact d.toRowRun.cut_entry_reference boundary source get ht, mem⟩

omit [DecidableEq Ty] in
theorem placed_of {steps : List (StepR Ty)} (nd : .deref ∉ steps) (parts : PartFree steps) :
    steps.all StepR.placed = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  cases x with
  | deref => exact absurd hx nd
  | part t w => exact absurd hx (parts t w)
  | _ => rfl

/-- A location a written place resolves to is rooted at the place's root, or
at one a valid reference's location is rooted at. -/
theorem resolved_state {pre : List (Ev Ty)} (hp : pre <+: d.node.evs) {p : RPlace Ty}
    (direct : ∀ z, p.root ≠ .state z) {l : Loc Ty} (hl : l ∈ resolve (d.captures pre).input p) :
    l.stateIn d.b := by
  intro n hn
  unfold resolve at hl
  split at hl
  · split at hl
    · rename_i g hg
      obtain ⟨l', mem, rfl⟩ := List.mem_map.mp hl
      refine RowBinding.state_root_at (d := d) hp (List.mem_of_find?_eq_some hg) mem n ?_
      cases l' <;> exact hn
    · rw [List.mem_singleton.mp hl] at hn
      exact absurd hn (direct n)
  · rw [List.mem_singleton.mp hl] at hn
    exact absurd hn (direct n)

/-- The set an entries formation reads its keys from is selected by a
location its written place resolves to. -/
theorem selecting_key {pre post : List (Ev Ty)} {y : String} {m keys : RPlace Ty} {i : Sym} {s : Store}
    {prior : List RowEvent} (events : d.node.evs = pre ++ .formEntries y m keys i :: post)
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input) {q : Place}
    (set : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs keys = some (.one q)) :
    Has (Selects d G s q) (resolve (d.captures pre).input keys) := by
  have he : Ev.formEntries y m keys i ∈ d.node.evs := by rw [events]; simp
  have hk : keys ∈ (Ev.formEntries y m keys i).places := by simp [Ev.places]
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  have clean := RowBinding.event_clean (d := d) events
  have checked : formationRejection d.context (d.captures pre).input keys = none := by
    simp only [evStep] at clean
    cases cm : formationRejection d.context (d.captures pre).input m with
    | some _ => simp [cm] at clean
    | none =>
      cases ck : formationRejection d.context (d.captures pre).input keys with
      | some _ => simp [cm, ck] at clean
      | none => rfl
  have access : accessRejection d.context (d.captures pre).input keys = none := by
    unfold formationRejection at checked
    cases hr : refToRefRejection d.context keys with
    | some x => simp [hr] at checked
    | none =>
      cases ha : accessRejection d.context (d.captures pre).input keys with
      | none => rfl
      | some x => simp [hr, ha] at checked
  obtain ⟨t, placed, isSet, fresh, typed⟩ := d.toRowRun.keys_checked events boundary set
  obtain ⟨l, hl, selected, known, bases⟩ := RowBinding.selecting_location boundary he
    (shared_of_witnesses atBoundary) (show y ∈ (Ev.formEntries y m keys i).boundRefs by simp [Ev.boundRefs])
    (fun x root => typed_user placed root) set fresh (FirstEvent.formation checked)
  have good := RowEdit.prefix_good (d := d.toRowRun) hp
  have paths := good.resolve (c := d.context) (p := keys)
    (by simpa using RowBinding.fresh_suffix fresh) trivial access l hl
  have named := node_named_place he hk
  have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp) named l hl
  refine ⟨l, hl, resolved_state hp (RowTail.place_not_state d.toRowRun he hk) hl, d.R.val d.m d.f,
    fun _ _ => rfl, reads_iff.mpr ⟨?_, ?_, selected.holds, known, ?_, ?_⟩⟩
  · exact placed_of (fun mem => paths.known _ mem rfl) paths.knownParts
  · rintro a id suf rfl
    exact placed_of paths.suffix paths.suffixParts
  · cases l with
    | path => rfl
    | cover a id suf =>
      obtain ⟨start, map, wf, walked, run, capture⟩ := selected.mapped
      have typedSuf := bases a id suf rfl
      rw [map] at typedSuf
      have mapped : G.atKey q id = some start := (atKey_other plain.2.1).trans map
      have capture' : walked.matchesCapture suf [q] none = true := capture
      simp [Loc.typedBelow, Loc.readsBelow, mapped, wf, run, Held.targets, Held.base, capture', typedSuf]
  · have addr : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q = some t := by
      simpa only [RowEdit.selectionTyped, beq_iff_eq] using typed
    simp [addr, isSet]
where
  node_named_place {e : Ev Ty} (he : e ∈ d.node.evs) {p : RPlace Ty} (hp : p ∈ e.places) :
      ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false :=
    SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e he) hp

/-! ## A holder an event binds -/

/-- Each key set the capture of a new binding records is, before the event,
an argument's or selected by a dependency of the new holder. -/
theorem bound_depends {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input) (keyed : Keyed d G s (d.captures pre).input)
    {h : Holder Ty} (member : h ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : h.name ∈ e.boundRefs) (nonempty : ∃ t, t ∈ h.targets) {q : Place}
    (hq : q ∈ captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e h.name) :
    Depends d G s h.dependencies q := by
  have he : e ∈ d.node.evs := by rw [events]; simp
  have clean := RowBinding.event_clean (d := d) events
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) he).1
  have formed := (StateLanding.event_formed d.toRowRun he).1
  obtain ⟨p, _, _, place, _⟩ :=
    (((rowPrefixBindings C P Ty d).2 pre s prior boundary).2 e post events) h.name bound
  obtain ⟨_, deps, nd⟩ := StateLanding.formed_source (c := d.context) (a := (d.captures pre).input)
    typed formed clean member bound place
  have param : ∀ z, p.root = .refParam z → ∃ x ∈ d.b.params, x.1 = z := by
    intro z root
    obtain ⟨p0, slot, same⟩ := OuterEntry.formed_root d he bound place
    exact slot_param slot (same.trans root)
  rcases StateLanding.captureSelectors_cases place hq with inh | ⟨y, m, keys, i, rfl, inh | set⟩
  · exact (inherited events boundary atBoundary keyed bound nd
      (fun r hr => StateLanding.formation_valid clean place hr) param inh).imp id (deps _)
  · have named : h.name = y := by simpa [Ev.boundRefs] using bound
    obtain ⟨t, ht⟩ := nonempty
    have ndk : .deref ∉ (writtenSteps d.context keys).2 := by
      simp only [Ev.referentFormed, Bool.and_eq_true] at formed
      simpa using formed.2
    exact (inherited events boundary atBoundary keyed bound ndk
      (fun r hr => StateLanding.entries_valid clean hr) (fun z root => keys_param events root) inh).imp id
      fun has => StateLanding.keys_deps clean member named ht (.inr has)
  · have named : h.name = y := by simpa [Ev.boundRefs] using bound
    obtain ⟨t, ht⟩ := nonempty
    exact .inr (StateLanding.keys_deps clean member named ht
      (.inl (selecting_key events boundary atBoundary set)))

/-- A location selects the same key set in a store that differs only at
bindings with no root type. -/
theorem selects_moved {s u : Store} {rt : Root → Option Ty} {v : Valuation} {q : Place} {l : Loc Ty}
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (root : rootSel u d.f.act l.known.root = rootSel s d.f.act l.known.root)
    (reads : Reads d.R.tc v s rt d.f.act G q l) : Reads d.R.tc v u rt d.f.act G q l := by
  obtain ⟨known, holds⟩ := RowBinding.known_eq same root (RowKeyEdits.deref_free reads.known) reads.typed
    reads.selects
  refine ⟨reads.known, reads.suffix, holds, known,
    typedBelow_store same (RowKeyEdits.suffix_resolved reads) reads.below, ?_⟩
  rw [RowBinding.address_eq same]
  exact reads.key

/-! ## The event boundaries -/

/-- An event other than a begin keeps the relation. -/
theorem event_keyed {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (after : d.boundary (pre ++ [e]) u later) (atBoundary : Witnessed d G s (d.captures pre).input)
    (atNext : Witnessed d G u (d.captures (pre ++ [e])).input)
    (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) (keyed : Keyed d G s (d.captures pre).input) :
    Keyed d G u (d.captures (pre ++ [e])).input := by
  have he : e ∈ d.node.evs := by rw [events]; simp
  have input : (d.captures (pre ++ [e])).input = (evStep d.context (d.captures pre).input e).1 := by
    rw [(d.capturePositions (pre ++ [e])).2.2.1, (d.capturePositions pre).2.2.1, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  intro h member valid held root q hq
  obtain ⟨w', hw'⟩ := atNext h member valid
  rw [input] at member
  by_cases bound : h.name ∈ e.boundRefs
  · obtain ⟨kept, stored, _⟩ :=
      RowBinding.binding_lookups events bound boundary after (rowPrefixBindings C P Ty d).1
    obtain ⟨sel, _, _, now⟩ := stored h.name bound
    rw [root] at now
    have sels : held.selectors =
        captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e h.name := by
      rw [Option.some.inj now]
      cases sel <;> rfl
    rw [sels] at hq
    have noBegin := RowFormedStep.begins_none d.toRowRun he bound
    have types : d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s :=
      (boundary_types d noBegin after).trans (boundary_types d noBegin boundary).symm
    have same : ∀ r, (d.R.rootTy d.st.frames s r).isSome = true → u.root? r = s.root? r := by
      intro r ht
      apply kept r
      intro n hn eq
      rw [eq, RowBinding.binding_untyped (d := d) he hn] at ht
      simp at ht
    refine (bound_depends events boundary atBoundary keyed member bound ⟨w'.loc, hw'.1.2.2.1⟩ hq).imp id ?_
    rintro ⟨k, hk, state, v, vals, reads⟩
    have start : rootSel u d.f.act k.selector.known.root = rootSel s d.f.act k.selector.known.root := by
      cases hr : k.selector.known.root with
      | refParam z =>
        have unchanged := kept (.binding d.f.act (entryName z)) (by
          intro n hn eq
          obtain ⟨t, decl⟩ := RowBinding.binding_declared (d := d.toRowRun) he hn
          have user := RowTail.decl_not_machine d.toRowRun decl
          rw [← (Root.binding.inj eq).2, Creation.entry_machine] at user
          cases user)
        simp only [rootSel, unchanged]
      | state z =>
        have binder := state z hr
        have unchanged := kept (.binding d.f.act z) (by
          intro n hn eq
          have same := (Root.binding.inj eq).2
          exact RowBinding.binder_not_atomic (d := d) he hn (same ▸ binder))
        simp only [rootSel, unchanged]
      | binding _ => rfl
      | constant _ => rfl
    refine ⟨k, hk, state, v, vals, reads_iff.mpr ?_⟩
    rw [types]
    exact selects_moved same start (reads_iff.mp reads)
  · have free : h.name ∉ refWrites e := by
      intro hit
      rcases StateLanding.refWrites_mem hit with m | ⟨p, g, eq⟩
      · exact bound m
      · exact notBegin _ p g eq
    have before : h ∈ (d.captures pre).input.holders :=
      EntryHolder.earlier_of_unbound (h := h) (input := (d.captures pre).input) d.context [e]
        (by simpa using free) valid member
    have hc : Carried d pre e h := ⟨before, valid, member, free⟩
    obtain ⟨w, hw⟩ := atBoundary h before valid
    have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 _ u later after
    have count : (d.captures (pre ++ [e])).accesses =
        (d.captures pre).accesses + (evAccesses d.context (d.captures pre).input pre.length e).length := by
      obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
      rw [(d.capturePositions (pre ++ [e])).2.1, splitAt [e], hi, hn]
      simp [nodeAccessesFrom]
    have snap := prefixFacts.2.2.2.1
    rw [count] at snap
    have now := witness_kept events boundary atBoundary hc notBegin hw _ (Nat.le_refl _) u snap
    have eq : held = w.held := Option.some.inj (root.symm.trans now.1.1)
    rw [eq] at hq
    refine (keyed h before valid w.held hw.1.1 q hq).imp id ?_
    rintro ⟨k, hk, state, v, vals, reads⟩
    exact ⟨k, hk, state, v, vals, reads_iff.mpr (RowKeyEdits.event_keeps events boundary atBoundary hc hk state
      vals (reads_iff.mp reads) notBegin _ (Nat.le_refl _) u snap)⟩

/-- At every event boundary of a row that begins no statement, each key set a
valid reference depends on is an argument's or is selected by a dependency
the analysis holds of it. -/
theorem boundaries_keyed (d : RowContext C P Ty) {G : TargetMap}
    (shared : frameShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input)
    (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) :
    ∀ pre s prior, d.boundary pre s prior → Keyed d G s (d.captures pre).input := by
  have witnesses := boundaries_of (begin_obligations d G) shared.1
  suffices main : ∀ n (pre : List (Ev Ty)), pre.length = n → ∀ s prior, d.boundary pre s prior →
      Keyed d G s (d.captures pre).input from fun pre => main pre.length pre rfl
  intro n
  induction n with
  | zero =>
    intro pre len s prior boundary
    obtain rfl := List.length_eq_zero_iff.mp len
    have pf := (rowPrefixCorrespondence C P Ty d).2.1 [] s prior boundary
    have count : (d.captures []).accesses = 0 := (d.capturePositions []).2.1
    have hs := pf.2.2.2.1
    rw [count] at hs
    have start : d.snapshot 0 = some d.m.store :=
      (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act)
        (initial := d.m.store)).storeBefore
    obtain rfl : s = d.m.store := Option.some.inj (hs.symm.trans start)
    have input : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    rw [input]
    exact shared.2.1
  | succ n ih =>
    intro pre len u later after
    rcases List.eq_nil_or_concat pre with rfl | ⟨init, e, rfl⟩
    · simp at len
    · rw [List.concat_eq_append] at after len ⊢
      obtain ⟨post, whole⟩ := after.1
      have events : d.node.evs = init ++ e :: post := whole.symm.trans (by simp)
      obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondence C P Ty d).1 init ⟨e :: post, events.symm⟩
      exact event_keyed events boundary after (witnesses init s prior boundary) (witnesses _ u later after)
        (noBegin e (by rw [events]; simp)) (ih init (by simpa using len) s prior boundary)

/-! ## A write -/

/-- An access a row makes is admitted [EFF-5]. -/
private theorem advance_admits {Q : Type} {r : StrandReach} {row next : Row Q} {s u : Store}
    {a : Access} {added : List RowEvent} (step : RowAdvance r row s a added next u) :
    ∃ holding, a.admitted holding = true := by
  cases step with
  | read _ hd _ => exact ⟨_, (Bool.and_eq_true_iff.mp hd).2⟩
  | consume _ hd _ _ => exact ⟨_, (Bool.and_eq_true_iff.mp hd).2⟩
  | write _ hd _ => exact ⟨_, (Bool.and_eq_true_iff.mp hd).2⟩
  | claim _ hd _ _ _ => exact ⟨_, (Bool.and_eq_true_iff.mp hd).2⟩

/-- An access that writes covers no key set of an argument: one outside the
activation is under a `writes` entry, whose places are apart from the key
set, and one through a statement's binding is excluded while an argument's
key set is in state (`atomicSelectors`) [EFF-5, WAIT-1]. -/
theorem entry_apart (d : RowContext C P Ty) (apart : entryKeysApart d.m.store d.b d.f.act)
    (x : RowAccess d.toRowRun) (writes : x.access.writes = true) {q : Place}
    (entry : EntryKey d.m.store d.b d.f.act q) : x.access.place.covers q = false := by
  obtain ⟨outside, rows⟩ := apart q entry
  cases hit : x.access.place.covers q with
  | false => rfl
  | true =>
    exfalso
    have root : q.root = x.access.place.root := (ov_covers_iff.mp hit).1
    rcases outsideWriteSource d.reached.1 d.running d.point d.body d.result (RowKept.covered_here x).2 writes with
      ⟨y, own⟩ | ⟨c, fixed⟩ | ⟨e, he, cat, p, hp, covers⟩ | ⟨⟨o, inState⟩, c, st0, node, hat, sa, hsa, l, hl, y, hy⟩
    · rw [own] at root
      simp [outsideAct, root] at outside
    · have admits := advance_admits x.advance
      simp [Access.admitted, fixed] at admits
      simp [Access.writes, admits] at writes
    · have miss := rows e he cat p hp
      rw [ov_covers_trans covers hit] at miss
      cases miss
    · rw [RowEditEvents.node_at d.toRowRun] at hat
      simp only [Option.some.injEq, Prod.mk.injEq] at hat
      obtain ⟨rfl, rfl, rfl⟩ := hat
      obtain ⟨param, hparam, held, get, mem⟩ := entry
      have sources := stepRealizes_atomicSelectors d.toRowRun.stepRealized d.toRowRun.nodeAtRow
      simp only [atomicSelectors, Bool.and_eq_true] at sources
      have ok := List.all_eq_true.mp sources.2 param hparam
      rw [get] at ok
      have each := List.all_eq_true.mp (show held.selectors.all _ = true from ok) q mem
      simp only [root.trans inState, Bool.and_eq_true] at each
      have quiet := each.1
      simp only [Node.noLocalState, Bool.and_eq_true] at quiet
      have none := List.all_eq_true.mp (List.all_eq_true.mp quiet.2 sa hsa) l hl
      simp [hy] at none

/-- A reference no record between an access and a later event boundary binds is
held before the access if it is held at the boundary. -/
theorem held_before (x : RowAccess d.toRowRun) {r : String} {tail : List RowEvent}
    {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior)
    (htail : prior = (x.prior ++ x.added) ++ tail) (unbound : ¬ BindsRoot (.binding d.f.act r) tail)
    (free : ¬ BindsRoot (.binding d.f.act r) x.added) {held : Held} {ts : List Place}
    (root : u.root? (.binding d.f.act r) = some held) (targets : held.targets = some ts) :
    x.before.root? (.binding d.f.act r) = some held := by
  have total : (RowEvent.accesses x.prior).length + 1 ≤ (RowEvent.accesses prior).length := by
    rw [htail, accesses_length_append, added_count x]
    omega
  have within : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨_, _, _, _, exec⟩ := cut
    obtain ⟨rest, all⟩ := own_execRow_extends _ _ _ _ _ _ _ exec
    rw [all, accesses_length_append]
    exact Nat.le_add_right _ _
  have back : ∀ k v, (RowEvent.accesses x.prior).length + k ≤ (RowEvent.accesses prior).length →
      d.snapshot ((RowEvent.accesses x.prior).length + k) = some v →
      v.root? (.binding d.f.act r) = some held → x.before.root? (.binding d.f.act r) = some held := by
    intro k
    induction k with
    | zero =>
      intro v _ snap get
      rw [Nat.add_zero] at snap
      have eq := Option.some.inj (snap.symm.trans x.path.storeBefore)
      rw [← eq]
      exact get
    | succ k ih =>
      intro v le snap get
      obtain ⟨y, index⟩ := d.toRowRun.access_at ((RowEvent.accesses x.prior).length + k) (by omega)
      have next := y.snapshot_after
      rw [index, Nat.add_assoc, snap] at next
      obtain rfl := Option.some.inj next
      have here : d.snapshot ((RowEvent.accesses x.prior).length + k) = some y.before := by
        rw [← index]
        exact y.path.storeBefore
      obtain ⟨rest, final⟩ := own_execRow_extends _ _ _ _ _ _ _ y.rest
      have acts := d.stepChecks.1
      simp only [stepActs, Bool.and_eq_true] at acts
      have claims : ∀ a value, RowEvent.access a value ∈ y.added → a.claim = true →
          (value.bind Held.targets).isNone = true := by
        intro a value inside claim
        have all := List.all_eq_true.mp acts.1.1.1 (.access a value) (by simp [final, inside])
        simp only [claim, Bool.not_true, Bool.false_or, Bool.and_eq_true] at all
        exact all.1
      rcases y.advance.reference_origin claims get targets with before | bind
      · exact ih y.before (by omega) here before
      · exfalso
        rcases Nat.eq_zero_or_pos k with rfl | pos
        · apply free
          have same := (RowAccess.same_records x y (by omega)).2
          exact ⟨_, _, by rw [same]; exact bind⟩
        · exact unbound (RowAccess.later_binds_to x y cut (by omega) (by omega) htail ⟨_, _, bind⟩)
  have last := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  rw [(d.toRowRun.capturePositions pre).2.1, ← cut.2.1] at last
  exact back ((RowEvent.accesses prior).length - (RowEvent.accesses x.prior).length) u (by omega)
    (by rw [Nat.add_sub_cancel' (by omega)]; exact last) root

/-- The write of an event that binds references is a whole binding with no
root type. -/
theorem bound_place {x : RowAccess d.toRowRun} {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (atEvent : x.atEvent pre e sa) (facts : x.factsAt sa) (nonread : sa.kind ≠ .read)
    (bound : e.boundRefs ≠ []) (s : Store) : d.R.rootTy d.st.frames s x.access.place.root = none := by
  obtain ⟨post, left, right, events, inside, _⟩ := atEvent
  obtain ⟨i, y0, hi, hsa, _⟩ := RowInvalidation.bound_write_at d.context _ _ e bound inside nonread
  subst hsa
  have matched := facts.2.1
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  have place : x.access.place = Place.binding d.f.act y0 := by
    obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp matched.2
    obtain rfl : l = bindingLoc y0 := List.mem_singleton.mp (show l ∈ [bindingLoc y0] from hl)
    have conc := (Bool.and_eq_true_iff.mp hit).1
    simpa [bindingLoc, concretizesB, concretize, formationStore, rootSel, Sel.places, Loc.known] using conc
  rw [place]
  exact RowBinding.binding_untyped (d := d) (by rw [events]; simp) (List.mem_of_getElem? hi)

/-- A place whose root has no type covers no key set a dependency selects. -/
theorem untyped_apart {s : Store} {a q : Place} {ks : List (SelectionDep Ty)}
    (untyped : d.R.rootTy d.st.frames s a.root = none) (dep : HasSet (Selects d G s q) ks) :
    a.covers q = false := by
  obtain ⟨k, _, _, v, _, reads⟩ := dep
  obtain ⟨t, typed, _⟩ := RowKeyEdits.reads_typed (reads_iff.mp reads)
  exact RowKeyEdits.untyped_misses untyped typed

end

/-! ## The statement -/

/-- An access that writes covers no key set a reference that survives it
depends on. -/
theorem rowSelectorsApart : RowSelectorsApart := by
  intro C P Ty _ _ d x h w _ survives free selected writes
  obtain ⟨G, shared⟩ := d.shared
  obtain ⟨pre', u, prior', cut, member', valid, tail, htail, unbound⟩ := id survives
  refine List.any_eq_false.mpr fun q hq => ?_
  rw [Bool.not_eq_true]
  have read : x.access.kind ≠ .read := by
    intro eq
    simp [Access.writes, eq] at writes
  obtain ⟨pre, e, sa, atEvent⟩ := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).1
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).2 pre e sa atEvent
  have nonread : sa.kind ≠ .read := by
    have matched := facts.2.1
    simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
    rw [← matched.1.1.1]
    exact read
  have holds := (RowEdit.selected_known selected).1
  obtain ⟨post, left, right, events, inside, count⟩ := id atEvent
  by_cases opens : ∃ n p g, e = .atomicBegin n p g
  · obtain ⟨n, p, g, rfl⟩ := opens
    obtain ⟨rfl, rfl, only⟩ := begin_alone (d := d.toRowRun) events
    have named := RowInvalidation.begin_binder_named only survives free
    have member : h ∈ d.input.holders := by
      have out : d.output = (d.captures d.node.evs).input :=
        ((d.capturePositions d.node.evs).2.2.1.trans d.output_after.symm).symm
      have mem : h ∈ d.output.holders := by
        rw [out, ← (RowInvalidation.begin_boundary only cut htail).1]
        exact member'
      rw [d.output_after, only] at mem
      exact EntryHolder.earlier_of_unbound (h := h) (input := d.input) d.context [.atomicBegin n p g]
        (by simpa [refWrites, Ev.boundRefs] using named.symm) valid mem
    obtain ⟨place, roots⟩ := begin_write d only x read
    rcases shared.2.1 h member valid w.held ((roots _).symm.trans holds) q hq with entry | dep
    · exact entry_apart d shared.2.2 x writes entry
    · refine untyped_apart (d := d) (G := G) (s := d.m.store) ?_ dep
      rw [place]
      exact binder_untyped (d := d.toRowRun) (binder_mem (d := d.toRowRun) only) d.m.store
  have notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard := fun n p g eq => opens ⟨n, p, g, eq⟩
  have noBegin : ∀ e' ∈ d.node.evs, ∀ n p guard, e' ≠ .atomicBegin n p guard := by
    rintro e' he' n p g rfl
    have only := d.toRowRun.atomic_only he'
    have mem : e ∈ d.node.evs := by rw [events]; simp
    rw [only] at mem
    exact notBegin n p g (List.mem_singleton.mp mem)
  have keyedAt := boundaries_keyed d shared noBegin
  have witnesses := boundaries_of (begin_obligations d G) shared.1
  by_cases unwritten : refWrites e = []
  · have hc := carried_of_unwritten atEvent unwritten survives
    obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondence C P Ty d).1 pre ⟨e :: post, events.symm⟩
    have atBoundary := witnesses pre s prior boundary
    have le : left.length ≤ (evAccesses d.context (d.captures pre).input pre.length e).length := by
      rw [inside, List.length_append, List.length_cons]
      omega
    have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
      rw [← count]
      exact x.path.storeBefore
    obtain ⟨w0, hw0⟩ := atBoundary h hc.1 hc.2.1
    have now := witness_kept events boundary atBoundary hc notBegin hw0 _ le x.before snap
    have eq : w.held = w0.held := Option.some.inj (holds.symm.trans now.1.1)
    rw [eq] at hq
    rcases keyedAt pre s prior boundary h hc.1 hc.2.1 w0.held hw0.1.1 q hq with
      entry | ⟨k, hk, state, v, vals, reads⟩
    · exact entry_apart d shared.2.2 x writes entry
    · have start := reads_iff.mp reads
      exact (RowKeyEdits.access_keeps events boundary atBoundary inside count
        (walk (begin_obligations d G) events boundary atBoundary left.length le x.before snap) hc hk state vals
        start (RowKeyEdits.event_keeps events boundary atBoundary hc hk state vals start notBegin _ le x.before snap)
        read notBegin).1
  · have bound : e.boundRefs ≠ [] := by
      intro empty
      apply unwritten
      unfold refWrites
      rw [empty]
      cases e with
      | atomicBegin n p g => exact (notBegin n p g rfl).elim
      | _ => rfl
    obtain ⟨w0, hw0⟩ := witnesses _ _ _ cut h member' valid
    have now := held_before x cut htail unbound free hw0.1.1 hw0.1.2.1
    have eq : w.held = w0.held := Option.some.inj (holds.symm.trans now)
    rw [eq] at hq
    rcases keyedAt _ _ _ cut h member' valid w0.held hw0.1.1 q hq with entry | dep
    · exact entry_apart d shared.2.2 x writes entry
    · exact untyped_apart (bound_place atEvent facts nonread bound u) dep

end Kernel.RowKeySets
