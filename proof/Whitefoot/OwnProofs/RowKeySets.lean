import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.RowInvalidation
import Whitefoot.OwnProofs.RowOuterEntry
import Whitefoot.OwnProofs.RowKeyEdits
import Whitefoot.OwnProofs.FrozenBindings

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

/-- Whether the key set or handle `q` lies in a frozen value, which no access
writes, is an argument's, or is selected in store `s` by one of the locations
`ks` a reference stands on. -/
def Depends (d : RowContext C P Ty) (G : TargetMap) (s : Store) (ks : List (Loc Ty)) (q : Place) : Prop :=
  q.root.isFrozen = true ∨ EntryKey d.m.store d.b d.f.act q ∨ Has (Selects d G s q) ks

/-- `keysShared` at a store of the row, with the arguments' key sets as the
row found them. -/
def Keyed (d : RowContext C P Ty) (G : TargetMap) (s : Store) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ held, s.root? (.binding d.f.act h.name) = some held →
    (∀ q ∈ held.selectors, Depends d G s h.supports q) ∧
    (held.intoFrozen = true → d.b.isRef h.name = true →
      FrozenAt d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G h held)

variable {d : RowContext C P Ty} {G : TargetMap}

/-! ## What a carried reference holds -/

/-- A valid holder is a reference variable, and holds a reference. -/
theorem witnessed_held {s : Store} {h : Holder Ty} (w : WitnessedAt d G s h) :
    d.b.isRef h.name = true ∧
      ∃ held ts, s.root? (.binding d.f.act h.name) = some held ∧ held.targets = some ts := by
  rcases w with ⟨held, root, inside, ref⟩ | ⟨w, hw⟩
  · refine ⟨ref, held, ?_⟩
    cases held with
    | owned => cases inside
    | ref q ks => exact ⟨_, root, rfl⟩
    | range b es ks => exact ⟨_, root, rfl⟩
  · obtain ⟨root, places, _, _, qualified, _⟩ := hw.1
    refine ⟨?_, w.held, w.targets, root, places⟩
    unfold Held.qualified at qualified
    split at qualified
    · rename_i decl _
      simp [Body.isRef, decl]
    · cases qualified

theorem event_total {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post) :
    (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input pre.length e).length ≤
      (RowEvent.accesses d.events).length := by
  obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
  rw [d.toRowRun.access_count, events, splitAt (e :: post), hi, hn, List.length_append]
  simp only [nodeAccessesFrom, List.length_append]
  omega

/-- An event keeps the binding of a reference variable it does not write, so
the variable holds one reference throughout. -/
theorem held_kept {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent} {n : String}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior) (ref : d.b.isRef n = true)
    (free : n ∉ refWrites e) {held : Held} (root : s.root? (.binding d.f.act n) = some held) :
    ∀ i, i ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + i) = some t → t.root? (.binding d.f.act n) = some held := by
  have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary
  have total := event_total events
  intro i
  induction i with
  | zero =>
    intro _ t ht
    rw [Nat.add_zero] at ht
    obtain rfl : t = s := Option.some.inj (ht.symm.trans prefixFacts.2.2.2.1)
    exact root
  | succ i ih =>
    intro le t ht
    obtain ⟨x, hx⟩ := d.toRowRun.access_at ((d.captures pre).accesses + i) (by omega)
    have before : d.snapshot ((d.captures pre).accesses + i) = some x.before := by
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
    obtain ⟨left, sa, right, split, len⟩ := split_at
      (evAccesses d.widths d.context (d.captures pre).input pre.length e) i (Nat.lt_of_succ_le le)
    have atEvent : x.atEvent pre e sa := ⟨post, left, right, events, split, by rw [hx, len]⟩
    exact (root_after x.advance (reference_kept events boundary atEvent read ref free)).trans old

/-- A store the row passes has the frozen values it found and the parameters'
targets. -/
theorem fixed_at {n : Nat} {t : Store} (le : n ≤ (RowEvent.accesses d.events).length) (snap : d.snapshot n = some t) :
    t.frozenRoots = d.m.store.frozenRoots ∧
      ∀ name, rootSel t d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  have refs := rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · obtain ⟨x, hx⟩ := d.toRowRun.access_at n lt
    have before : d.snapshot (RowEvent.accesses x.prior).length = some x.before := x.path.storeBefore
    rw [hx] at before
    obtain rfl : t = x.before := Option.some.inj (snap.symm.trans before)
    exact ⟨RowEdit.prefix_frozen x.path, (refs.1 x).1⟩
  · obtain rfl : t = d.store := Option.some.inj (snap.symm.trans (RowPrefixReferencesProof.final_snapshot d))
    obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
    exact ⟨RowEdit.prefix_frozen path, refs.2.1⟩

/-- A location that leads a reference into a frozen value, before an event
other than a begin that keeps the reference, does so at each of the event's
accesses and after the last. -/
theorem frozen_kept {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent} {h : Holder Ty}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input) (hc : Carried d pre e h)
    (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) {held : Held}
    (old : FrozenAt d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G h held) :
    ∀ n, n ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + n) = some t →
        FrozenAt d.R.tc (d.R.val d.m d.f) t (d.R.rootTy d.st.frames t) d.b d.f.act G h held := by
  intro n le t snap
  have total := event_total events
  have start := ((rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary).2.2.2.1
  obtain ⟨frozenS, paramS⟩ := fixed_at (d := d) (by omega) start
  obtain ⟨frozenT, paramT⟩ := fixed_at (d := d) (by omega) snap
  refine FrozenBindings.frozenAt_kept (RowBinding.boundary_ranges boundary)
    (RowEdit.frozen_root (frozenT.trans frozenS.symm)) (fun name => (paramT name).trans (paramS name).symm)
    (fun l hl mem => ((RowEdit.prefix_good (d := d.toRowRun) boundary.1).holders.paths h hc.1 l hl).known _ mem rfl)
    (fun k hk state q _ reads handle => ?_) old
  obtain ⟨after, same, value⟩ :=
    RowKeyEdits.event_keeps events boundary atBoundary hc hk state (KeyVals.refl _) reads notBegin n le t snap
  refine ⟨after, by rw [same]; exact handle, ?_⟩
  cases typed : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q with
  | none => simp [typed] at handle
  | some ty => exact value ty typed (by simpa [typed] using handle)

/-! ## The key sets a place inherits, and the selecting set itself -/

/-- A typed place rooted at a binding names a declared one. -/
theorem typed_user {p : RPlace Ty} {t : Ty} (typed : d.b.placeTy d.R.tc p = some t) {x : String}
    (root : p.root = .binding x) : machineName x = false := by
  unfold Body.placeTy at typed
  simp only [root] at typed
  cases hd : d.b.decl? x with
  | none => simp [hd] at typed
  | some m => exact RowTail.decl_not_machine d.toRowRun hd

/-- The locations a place a program writes stands on: the key sets of its
reference variable and the handles its locations and they cross. -/
def supportsOf (a : AState Ty) (p : RPlace Ty) : List (Loc Ty) :=
  let sets := (dependenciesOf a p).map (·.selector)
  sets ++ (resolve a p ++ sets).filterMap Loc.handlePart

omit [DecidableEq Ty] in
/-- A place through a reference variable stands on what the variable does. -/
theorem supports_through {a : AState Ty} {c : Ctx Ty} {p : RPlace Ty} {r : String} {g : Holder Ty}
    (hh : holderOf c p = some r) (hf : a.holders.find? (·.name == r) = some g) {k : Loc Ty} (hk : k ∈ g.supports) :
    k ∈ supportsOf a p := by
  obtain ⟨rest, rfl, _⟩ := RowBinding.holder_shape hh
  have sets : (dependenciesOf a ⟨.binding r, .deref :: rest⟩).map (·.selector) = g.dependencies.map (·.selector) := by
    simp only [dependenciesOf, hf, List.map_map]
    rfl
  unfold supportsOf
  rw [sets]
  rcases List.mem_append.mp hk with set | part
  · exact List.mem_append_left _ set
  obtain ⟨l, hl, part⟩ := List.mem_filterMap.mp part
  refine List.mem_append_right _ ?_
  rcases List.mem_append.mp hl with target | set
  · refine List.mem_filterMap.mpr ⟨l.extend rest, List.mem_append_left _ ?_, FrozenBindings.handlePart_extend rest part⟩
    simp only [resolve, hf]
    exact List.mem_map_of_mem target
  · exact List.mem_filterMap.mpr ⟨l, List.mem_append_right _ set, part⟩

omit [DecidableEq Ty] in
/-- A holder whose targets are a place's locations and that keeps the place's
key sets stands on what the place does. -/
theorem supports_formed {a : AState Ty} {p : RPlace Ty} {h : Holder Ty} (targets : h.targets = resolve a p)
    (deps : ∀ P, HasSet P (dependenciesOf a p) → HasSet P h.dependencies) {k : Loc Ty} (hk : k ∈ supportsOf a p) :
    k ∈ h.supports := by
  have sets : ∀ l ∈ (dependenciesOf a p).map (·.selector), l ∈ h.dependencies.map (·.selector) := by
    intro l hl
    obtain ⟨dep, mem, rfl⟩ := List.mem_map.mp hl
    obtain ⟨dep', mem', eq⟩ := deps (· = dep.selector) ⟨dep, mem, rfl⟩
    exact List.mem_map.mpr ⟨dep', mem', eq⟩
  rcases List.mem_append.mp hk with set | part
  · exact List.mem_append_left _ (sets k set)
  obtain ⟨l, hl, part⟩ := List.mem_filterMap.mp part
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨l, ?_, part⟩)
  rw [targets]
  exact (List.mem_append.mp hl).elim (List.mem_append_left _) fun set => List.mem_append_right _ (sets l set)

omit [DecidableEq Ty] in
/-- A holder that keeps the locations and key sets of a place among its own
key sets stands on what the place does. -/
theorem supports_keys {a : AState Ty} {p : RPlace Ty} {h : Holder Ty}
    (deps : ∀ P, Has P (resolve a p) ∨ HasSet P (dependenciesOf a p) → HasSet P h.dependencies) {k : Loc Ty}
    (hk : k ∈ supportsOf a p) : k ∈ h.supports := by
  have sets : ∀ l, l ∈ resolve a p ∨ l ∈ (dependenciesOf a p).map (·.selector) →
      l ∈ h.dependencies.map (·.selector) := by
    intro l hl
    obtain ⟨dep', mem', eq⟩ := deps (· = l) (hl.imp (fun mem => ⟨l, mem, rfl⟩) fun mem => by
      obtain ⟨dep, mem, eq⟩ := List.mem_map.mp mem
      exact ⟨dep, mem, eq⟩)
    exact List.mem_map.mpr ⟨dep', mem', eq⟩
  rcases List.mem_append.mp hk with set | part
  · exact List.mem_append_left _ (sets k (.inr set))
  obtain ⟨l, hl, part⟩ := List.mem_filterMap.mp part
  exact List.mem_append_right _
    (List.mem_filterMap.mpr ⟨l, List.mem_append_right _ (sets l (List.mem_append.mp hl)), part⟩)

theorem Depends.imp {s : Store} {ks ks' : List (Loc Ty)} {q : Place} (h : Depends d G s ks q)
    (sub : ∀ k ∈ ks, k ∈ ks') : Depends d G s ks' q :=
  Or.imp id (Or.imp id fun ⟨k, hk, at'⟩ => ⟨k, sub k hk, at'⟩) h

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
    Depends d G s (supportsOf (d.captures pre).input p) q := by
  rcases StateLanding.pathSel_cases nd hq with ⟨r, hr, source⟩ | ⟨z, root, held, get, mem⟩
  · obtain ⟨g, found, ok⟩ := valid r hr
    have named : g.name = r := by simpa using List.find?_some found
    have gm := List.mem_of_find?_eq_some found
    obtain ⟨_, held, ts, own, targets⟩ := witnessed_held (atBoundary g gm ok)
    have mem : q ∈ held.selectors := by
      rw [named] at own
      rcases source with ⟨keys, newest, mem⟩ | ⟨_, held', other, mem⟩
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp newest
        rw [RowFormedStep.captured_selectors d _ pre rfl boundary hb own targets]
        exact mem
      · rw [own] at other
        rw [Option.some.inj other]
        exact mem
    exact ((keyed g gm ok held own).1 q mem).imp fun k hk => supports_through hr found hk
  · obtain ⟨ts, ht⟩ := StateLanding.targets_of_selector mem
    obtain ⟨x, hx, eq⟩ := param z root
    have source : name ∈ d.node.evs.flatMap Ev.boundRefs :=
      List.mem_flatMap.mpr ⟨e, by rw [events]; simp, bound⟩
    exact .inr (.inl ⟨x, hx, held, by rw [eq]; exact d.toRowRun.cut_entry_reference boundary source get ht, mem⟩)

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

/-- The facts of a set an entries formation reads its keys from. -/
theorem keys_ready {pre post : List (Ev Ty)} {y : String} {m keys : RPlace Ty} {i : Sym}
    (events : d.node.evs = pre ++ .formEntries y m keys i :: post) :
    formationRejection d.context (d.captures pre).input keys = none ∧
      accessRejection d.context (d.captures pre).input keys = none := by
  have clean := RowBinding.event_clean (d := d) events
  have checked : formationRejection d.context (d.captures pre).input keys = none := by
    simp only [evStep] at clean
    cases cm : formationRejection d.context (d.captures pre).input m with
    | some _ => simp [cm] at clean
    | none =>
      cases ck : formationRejection d.context (d.captures pre).input keys with
      | some _ => simp [cm, ck] at clean
      | none => rfl
  refine ⟨checked, ?_⟩
  unfold formationRejection at checked
  cases hr : refToRefRejection d.context keys with
  | some x => simp [hr] at checked
  | none =>
    cases ha : accessRejection d.context (d.captures pre).input keys with
    | none => rfl
    | some x => simp [hr, ha] at checked

/-- The set an entries formation reads its keys from is selected by a
location its written place resolves to. -/
theorem selecting_key {pre post : List (Ev Ty)} {y : String} {m keys : RPlace Ty} {i : Sym} {s : Store}
    {prior : List RowEvent} (events : d.node.evs = pre ++ .formEntries y m keys i :: post)
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input) {q : Place}
    (nf : q.root.isFrozen = false)
    (set : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs keys = some (.one q)) :
    Has (Selects d G s q) (resolve (d.captures pre).input keys) := by
  have he : Ev.formEntries y m keys i ∈ d.node.evs := by rw [events]; simp
  have hk : keys ∈ (Ev.formEntries y m keys i).places := by simp [Ev.places]
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨checked, access⟩ := keys_ready events
  obtain ⟨t, placed, isSet, fresh, typed⟩ := d.toRowRun.keys_checked events boundary set
  obtain ⟨l, hl, selected, known, bases⟩ := RowBinding.selecting_location boundary he
    (shared_of_witnesses atBoundary) (show y ∈ (Ev.formEntries y m keys i).boundRefs by simp [Ev.boundRefs])
    (fun x root => typed_user placed root) set fresh nf (FirstEvent.formation checked)
  have good := RowEdit.prefix_good (d := d.toRowRun) hp
  have paths := good.resolve (c := d.context) (p := keys)
    (by simpa using RowBinding.fresh_suffix fresh) trivial access l hl
  have named := node_named_place he hk
  have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp) named l hl
  refine ⟨l, hl, resolved_state hp (RowTail.place_not_state d.toRowRun he hk) hl, d.R.val d.m d.f,
    fun _ _ => rfl, reads_iff.mpr ⟨?_, ?_, selected.holds, known, ?_, ?_⟩⟩
  · exact FrozenBindings.placed_of (fun mem => paths.known _ mem rfl) paths.knownParts
  · rintro a id suf _ rfl
    exact FrozenBindings.placed_of paths.suffix paths.suffixParts
  · cases l with
    | path => rfl
    | cover a id suf _ =>
      obtain ⟨start, map, wf, walked, run, capture⟩ := selected.mapped
      have typedSuf := bases a id suf _ rfl
      rw [map] at typedSuf
      have mapped : G.atKey q id = some start := (atKey_other plain.2.1).trans map
      have capture' : walked.matchesCapture suf [q] none = true := capture
      simp [Loc.typedBelow, Loc.readsBelow, mapped, wf, run, Held.targets, Held.base, capture', typedSuf]
  · have addr : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q = some t := by
      rw [← RowEdit.address_root (d.typesIn_of nf)]
      simpa only [RowEdit.selectionTyped, beq_iff_eq] using typed
    simp [addr, TypeCells.selects, isSet]
where
  node_named_place {e : Ev Ty} (he : e ∈ d.node.evs) {p : RPlace Ty} (hp : p ∈ e.places) :
      ∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false :=
    SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e he) hp

/-! ## A holder an event binds -/

/-- The premises of a formation at an event boundary: what the reference
variables a place starts at hold there. -/
theorem formed_lookup {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior) {name : String}
    (bound : name ∈ e.boundRefs) {p : RPlace Ty} (user : ∀ x, p.root = .binding x → machineName x = false)
    {sel : Sel} (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel) :
    (∀ name, p.root = .refParam name →
      rootSel d.m.store d.f.act (.refParam name) = rootSel s d.f.act (.refParam name)) ∧
    ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding d.f.act name) = some (x.capture ks) →
      (d.captures pre).refs.lookup name = none ∨ (d.captures pre).refs.lookup name = some (some x) := by
  have source : name ∈ d.node.evs.flatMap Ev.boundRefs :=
    List.mem_flatMap.mpr ⟨e, by rw [events]; simp, bound⟩
  obtain ⟨row, path, _⟩ := boundary.2.2
  refine ⟨fun name root => d.toRowRun.entry_root_agrees boundary source (RowBinding.refParam_present resolved root),
    fun name x ks root stored => ?_⟩
  rw [← d.toRowRun.written_lookup boundary source (user name root)]
  exact RowBinding.prefix_newest path (d.toRowRun.cut_claims boundary) d.f.act name stored

/-- A holder an event binds has a location. -/
theorem holder_nonempty {pre : List (Ev Ty)} {e : Ev Ty} (hp : pre ++ [e] <+: d.node.evs) {h : Holder Ty}
    (member : h ∈ (d.captures (pre ++ [e])).input.holders) (bound : h.name ∈ e.boundRefs) : ∃ t, t ∈ h.targets := by
  have found : (d.captures (pre ++ [e])).input.holders.find? (·.name == h.name) = some h :=
    (RowEdit.prefix_good (d := d.toRowRun) hp).holders.lookup member
  obtain ⟨b, mem, targets⟩ : ∃ b ∈ (d.captures (pre ++ [e])).rev, b.targets =
      (((d.captures (pre ++ [e])).input.holders.find? (·.name == h.name)).map (·.targets)).getD [] := by
    rw [StateLanding.captures_snoc]
    exact ⟨_, List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem bound)), rfl⟩
  obtain ⟨⟨t, ht⟩, _⟩ := StateLanding.capture_matched d.toRowRun hp mem
  rw [targets, found] at ht
  exact ⟨t, ht⟩

/-- The handle a place crosses is selected by the part of one of its locations
that leads to it. -/
theorem crossed_key {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (atBoundary : Witnessed d G s (d.captures pre).input) {name : String} (bound : name ∈ e.boundRefs)
    {p : RPlace Ty} (user : ∀ x, p.root = .binding x → machineName x = false)
    (nd : .deref ∉ (writtenSteps d.context p).2) (ready : FirstEvent.Ready d.context (d.captures pre).input p)
    (paths : Joins.Paths (fun _ => True) (resolve (d.captures pre).input p))
    (plain : ∀ l ∈ resolve (d.captures pre).input p, SelectorIdentities.Plain (d.j + 1) l)
    (state : ∀ l ∈ resolve (d.captures pre).input p, l.stateIn d.b) {sel : Sel}
    (resolved : resolveFormation d.context (d.R.val d.m d.f) s d.f.act (d.captures pre).refs p = some sel)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesIn s (d.captures pre) p) d.f.act
      (d.captures pre).refs p = some sel) {q : Place}
    (cross : q ∈ crossedHandle d.R.tc d.b (d.R.val d.m d.f) s s d.f.act (d.captures pre).refs p) :
    Has (Selects d G s q) (supportsOf (d.captures pre).input p) := by
  obtain ⟨saved, lookup⟩ := formed_lookup events boundary bound user resolved
  obtain ⟨l, hl, k, hk, reads, _⟩ := FrozenBindings.crossed_location (c := d.context) (rt := d.R.rootTy d.st.frames s)
    (RowEdit.prefix_good (d := d.toRowRun) boundary.1) (shared_of_witnesses atBoundary)
    (RowBinding.boundary_ranges boundary) (fun _ => d.typesIn_of) ready nd saved lookup fresh paths
    (fun l hl b id ss cr eq => by
      have at' := plain l hl
      rw [eq] at at'
      exact at'.2.1) cross
  refine ⟨k, List.mem_append_right _ (List.mem_filterMap.mpr ⟨l, List.mem_append_left _ hl, hk⟩), fun n root => ?_,
    d.R.val d.m d.f, KeyVals.refl _, reads_iff.mpr reads⟩
  exact state l hl n ((Loc.handle_root hk).symm.trans root)

/-- What the capture of a new binding records, before the event: each key set
and handle is an argument's or selected by a dependency of the new holder,
and a reference into a frozen value is selected through one of them. -/
theorem bound_keyed {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (after : d.boundary (pre ++ [e]) u later)
    (atBoundary : Witnessed d G s (d.captures pre).input) (keyed : Keyed d G s (d.captures pre).input)
    {h : Holder Ty} (member : h ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (bound : h.name ∈ e.boundRefs) (nonempty : ∃ t, t ∈ h.targets) {held : Held}
    (stored : u.root? (.binding d.f.act h.name) = some held) :
    (∀ q ∈ held.selectors, Depends d G s h.supports q) ∧
      (held.intoFrozen = true → d.b.isRef h.name = true →
        FrozenAt d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G h held) := by
  have he : e ∈ d.node.evs := by rw [events]; simp
  have clean := RowBinding.event_clean (d := d) events
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole he)).1
  have formed := (StateLanding.event_formed d.toRowRun he).1
  obtain ⟨p, sel, reads, t, place, capture, resolved, _, _, fresh⟩ := RowBinding.binding_formation (d := d)
    (((rowPrefixBindings C P Ty d).2 pre s prior boundary).2 e post events) bound
  obtain ⟨sel', _, capture', now⟩ :=
    (RowBinding.binding_lookups events bound boundary after (rowPrefixBindings C P Ty d).1).2.1 h.name bound
  obtain rfl : sel = sel' := Eq.symm <| congrArg (fun x : Store × Sel × List (Nat × Place) => x.2.1)
    (Option.some.inj (capture'.symm.trans capture))
  rw [stored] at now
  obtain rfl := Option.some.inj now
  obtain ⟨targets, deps, nd⟩ := StateLanding.formed_source (c := d.context) (a := (d.captures pre).input)
    typed formed clean member bound place
  obtain ⟨_, ready, _⟩ := RowBinding.binding_ready (d := d) events member bound place
  have hp : pre ++ [e] <+: d.node.evs := ⟨post, by rw [events]; simp⟩
  have input : (d.captures (pre ++ [e])).input = (evStep d.context (d.captures pre).input e).1 := by
    rw [(d.capturePositions (pre ++ [e])).2.2.1, (d.capturePositions pre).2.2.1, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have member' : h ∈ (d.captures (pre ++ [e])).input.holders := by rw [input]; exact member
  have paths : Joins.Paths (fun _ => True) (resolve (d.captures pre).input p) := by
    rw [← targets]
    exact (RowEdit.prefix_good (d := d.toRowRun) hp).holders.paths h member'
  have plain : ∀ l ∈ resolve (d.captures pre).input p, SelectorIdentities.Plain (d.j + 1) l := by
    rw [← targets]
    exact (RowKeyEdits.prefix_separate d.toRowRun hp h member').targets
  have state : ∀ l ∈ resolve (d.captures pre).input p, l.stateIn d.b := by
    rw [← targets]
    exact fun l hl => RowBinding.state_root_at (d := d) hp member' hl
  have user : ∀ x, p.root = .binding x → machineName x = false := fun x root =>
    d.toRowRun.formed_root_written he place root
  have param : ∀ z, p.root = .refParam z → ∃ x ∈ d.b.params, x.1 = z := by
    intro z root
    obtain ⟨p0, slot, same⟩ := OuterEntry.formed_root d he bound place
    exact RowFormedStep.slot_param slot (same.trans root)
  have selectors : (sel.capture (captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e
      h.name)).selectors = captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e h.name := by
    cases sel <;> rfl
  constructor
  · intro q hq
    rw [selectors] at hq
    rcases StateLanding.captureSelectors_cases place hq with (inh | cross) | ⟨y, m, keys, i, q', rfl, set, entries⟩
    · exact (inherited events boundary atBoundary keyed bound nd
        (fun r hr => StateLanding.formation_valid clean place hr) param inh).imp
          fun k hk => supports_formed targets deps hk
    · obtain ⟨k, hk, selects⟩ :=
        crossed_key events boundary atBoundary bound user nd ready paths plain state resolved fresh cross
      exact .inr (.inr ⟨k, supports_formed targets deps hk, selects⟩)
    have named : h.name = y := by simpa [Ev.boundRefs] using bound
    obtain ⟨t, ht⟩ := nonempty
    have kept : ∀ P, Has P (resolve (d.captures pre).input keys) ∨ HasSet P (dependenciesOf (d.captures pre).input keys) →
        HasSet P h.dependencies := fun P has => StateLanding.keys_deps clean member named ht has
    have ndk : .deref ∉ (writtenSteps d.context keys).2 := by
      simp only [Ev.referentFormed, Bool.and_eq_true] at formed
      simpa using formed.2
    rcases entries with (inh | cross) | rfl
    · exact (inherited events boundary atBoundary keyed bound ndk
        (fun r hr => StateLanding.entries_valid clean hr) (fun z root => RowFormedStep.keys_param events root) inh).imp
          fun k hk => supports_keys kept hk
    · obtain ⟨checked, access⟩ := keys_ready events
      obtain ⟨t, placed, _, freshK, _⟩ := d.toRowRun.keys_checked events boundary set
      have hk : keys ∈ (Ev.formEntries y m keys i).places := by simp [Ev.places]
      obtain ⟨k, hk, selects⟩ := crossed_key events boundary atBoundary bound
        (fun x root => typed_user placed root) ndk (FirstEvent.formation checked)
        ((RowEdit.prefix_good (d := d.toRowRun) boundary.1).resolve (c := d.context) (by simpa using ndk) trivial access)
        (SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun boundary.1)
          (SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun _ he) hk))
        (fun l hl => resolved_state boundary.1 (RowTail.place_not_state d.toRowRun he hk) hl) set freshK cross
      exact .inr (.inr ⟨k, supports_keys kept hk, selects⟩)
    · cases nf : q.root.isFrozen with
      | true => exact .inl nf
      | false =>
        obtain ⟨k, hk, selects⟩ := selecting_key events boundary atBoundary nf set
        obtain ⟨dep, mem, eq⟩ := kept (· = k) (.inl ⟨k, hk, rfl⟩)
        exact .inr (.inr ⟨k, eq ▸ Holder.selector_supports mem, selects⟩)
  · intro inside _
    obtain ⟨saved, lookup⟩ := formed_lookup events boundary bound user resolved
    obtain ⟨l, hl, holds, crosses⟩ := FrozenBindings.source_crosses (c := d.context)
      (rt := d.R.rootTy d.st.frames s) (RowEdit.prefix_good (d := d.toRowRun) boundary.1)
      (shared_of_witnesses atBoundary) (RowBinding.boundary_ranges boundary) (fun _ => d.typesIn_of) ready nd saved
      lookup fresh paths (fun l hl b id ss cr eq => by
        have at' := plain l hl
        rw [eq] at at'
        exact at'.2.1) ((RowBinding.capture_frozen sel _).symm.trans inside)
      (fun g gm ok held root inside ref => (keyed g gm ok held root).2 inside ref)
    refine ⟨l, by rw [targets]; exact hl, by cases sel <;> exact holds, crosses.imp id ?_⟩
    rintro ⟨k, q, hk, from_, reads, handle, enters⟩
    refine ⟨k, q, hk, ?_, fun n root => state l hl n ((Loc.handle_root hk).symm.trans root),
      reads_iff.mpr reads, handle, by cases sel <;> exact enters⟩
    rw [selectors]
    refine StateLanding.captureSelectors_supports place capture ?_
    refine from_.symm.imp (fun ⟨r, held, hr, root, mem⟩ => ?_) id
    obtain ⟨g, found, ok⟩ := ready.1 r hr
    have named : g.name = r := by simpa using List.find?_some found
    obtain ⟨_, held', ts, own, places⟩ := witnessed_held (atBoundary g (List.mem_of_find?_eq_some found) ok)
    rw [named, root] at own
    obtain rfl := Option.some.inj own
    obtain ⟨rest, rfl, _⟩ := RowBinding.holder_shape hr
    simp only [pathSelectors]
    cases newest : (d.captures pre).rev.find? (·.name == r) with
    | none => simpa [root] using mem
    | some b =>
      rw [RowFormedStep.captured_selectors d _ pre rfl boundary newest root places] at mem
      exact mem

/-! ## The event boundaries -/

/-- An event other than a begin keeps the relation. -/
theorem event_keyed {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store} {prior later : List RowEvent}
    (events : d.node.evs = pre ++ e :: post) (boundary : d.boundary pre s prior)
    (after : d.boundary (pre ++ [e]) u later) (atBoundary : Witnessed d G s (d.captures pre).input)
    (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) (keyed : Keyed d G s (d.captures pre).input) :
    Keyed d G u (d.captures (pre ++ [e])).input := by
  have he : e ∈ d.node.evs := by rw [events]; simp
  have input : (d.captures (pre ++ [e])).input = (evStep d.context (d.captures pre).input e).1 := by
    rw [(d.capturePositions (pre ++ [e])).2.2.1, (d.capturePositions pre).2.2.1, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  intro h member valid held root
  rw [input] at member
  by_cases bound : h.name ∈ e.boundRefs
  · obtain ⟨kept, _, _⟩ :=
      RowBinding.binding_lookups events bound boundary after (rowPrefixBindings C P Ty d).1
    have noBegin := RowShares.begins_none d.toRowRun he bound
    have types : d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s :=
      (boundary_types d noBegin after).trans (boundary_types d noBegin boundary).symm
    have same : ∀ r, (d.R.rootTy d.st.frames s r).isSome = true → u.root? r = s.root? r := by
      intro r ht
      apply kept r
      intro n hn eq
      rw [eq, RowBinding.binding_untyped (d := d) he hn] at ht
      simp at ht
    have param : ∀ z, rootSel u d.f.act (.refParam z) = rootSel s d.f.act (.refParam z) := by
      intro z
      have unchanged := kept (.binding d.f.act (entryName z)) (by
        intro n hn eq
        obtain ⟨t, decl⟩ := RowBinding.binding_declared (d := d.toRowRun) he hn
        have user := RowTail.decl_not_machine d.toRowRun decl
        rw [← (Root.binding.inj eq).2, Creation.entry_machine] at user
        cases user)
      simp only [rootSel, unchanged]
    have moved {k : Loc Ty} (state : k.stateIn d.b) {v : Valuation} {q : Place}
        (reads : Reads d.R.tc v s (d.R.rootTy d.st.frames s) d.f.act G q k) :
        Reads d.R.tc v u (d.R.rootTy d.st.frames u) d.f.act G q k := by
      have start : rootSel u d.f.act k.known.root = rootSel s d.f.act k.known.root := by
        cases hr : k.known.root with
        | refParam z => exact param z
        | state z =>
          have binder := state z hr
          have unchanged := kept (.binding d.f.act z) (by
            intro n hn eq
            have same := (Root.binding.inj eq).2
            exact RowBinding.binder_not_atomic (d := d) he hn (same ▸ binder))
          simp only [rootSel, unchanged]
        | binding _ => rfl
        | constant _ => rfl
      rw [types]
      exact RowKeyEdits.reads_store same start (RowKeyEdits.reads_outside reads fun _ => rfl) reads
    have nonempty : ∃ t, t ∈ h.targets :=
      holder_nonempty after.1 (by rw [input]; exact member) bound
    obtain ⟨keysOf, frozenOf⟩ := bound_keyed events boundary after atBoundary keyed member bound nonempty root
    refine ⟨fun q hq => Or.imp id (Or.imp id ?_) (keysOf q hq), fun inside ref => ?_⟩
    · rintro ⟨k, hk, state, v, vals, reads⟩
      exact ⟨k, hk, state, v, vals, reads_iff.mpr (moved state (reads_iff.mp reads))⟩
    · have hp : pre ++ [e] <+: d.node.evs := after.1
      have frozenS := RowEdit.prefix_frozen (Classical.choose_spec boundary.2.2).1
      have frozenU := RowEdit.prefix_frozen (Classical.choose_spec after.2.2).1
      refine FrozenBindings.frozenAt_kept (RowBinding.boundary_ranges boundary)
        (RowEdit.frozen_root (frozenU.trans frozenS.symm)) param
        (fun l hl mem => ((RowEdit.prefix_good (d := d.toRowRun) hp).holders.paths h
          (by rw [input]; exact member) l hl).known _ mem rfl)
        (fun k _ state q _ reads handle => ⟨moved state reads, ?_, ?_⟩) (frozenOf inside ref)
      · rw [types, RowBinding.address_eq same]
        exact handle
      · obtain ⟨t, typed, _⟩ := RowKeyEdits.reads_typed reads
        refine RowTail.get_congr (same q.root ?_)
        cases ht : d.R.rootTy d.st.frames s q.root with
        | none => simp [RowEdit.addressTy, ht] at typed
        | some _ => rfl
  · have free : h.name ∉ refWrites e := by
      intro hit
      rcases StateLanding.refWrites_mem hit with m | ⟨p, g, eq⟩
      · exact bound m
      · exact notBegin _ p g eq
    have before : h ∈ (d.captures pre).input.holders :=
      EntryHolder.earlier_of_unbound (h := h) (input := (d.captures pre).input) d.context [e]
        (by simpa using free) valid member
    have hc : Carried d pre e h := ⟨before, valid, member, free⟩
    have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 _ u later after
    have count : (d.captures (pre ++ [e])).accesses =
        (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
      obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
      rw [(d.capturePositions (pre ++ [e])).2.1, splitAt [e], hi, hn]
      simp [nodeAccessesFrom]
    have snap := prefixFacts.2.2.2.1
    rw [count] at snap
    obtain ⟨ref, held0, _, stored, _⟩ := witnessed_held (atBoundary h before valid)
    have now := held_kept events boundary ref free stored _ (Nat.le_refl _) u snap
    obtain rfl : held = held0 := Option.some.inj (root.symm.trans now)
    obtain ⟨keysOf, frozenOf⟩ := keyed h before valid held stored
    refine ⟨fun q hq => Or.imp id (Or.imp id ?_) (keysOf q hq), fun inside ref =>
      frozen_kept events boundary atBoundary hc notBegin (frozenOf inside ref) _ (Nat.le_refl _) u snap⟩
    rintro ⟨k, hk, state, v, vals, reads⟩
    exact ⟨k, hk, state, v, vals, reads_iff.mpr (RowKeyEdits.event_keeps events boundary atBoundary hc hk state
      vals (reads_iff.mp reads) notBegin _ (Nat.le_refl _) u snap).1⟩

/-- The store at a row's first boundary is the one the row begins in. -/
theorem start_store {s : Store} {prior : List RowEvent} (boundary : d.boundary [] s prior) : s = d.m.store := by
  have hs := ((rowPrefixCorrespondence C P Ty d).2.1 [] s prior boundary).2.2.2.1
  rw [(d.capturePositions []).2.1] at hs
  exact Option.some.inj (hs.symm.trans (RowPrefix.entry (r := d.st.reach) (start := d.start)
    (initial := d.m.store)).storeBefore)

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
    obtain rfl := start_store boundary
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
      exact event_keyed events boundary after (witnesses init s prior boundary)
        (noBegin e (by rw [events]; simp)) (ih init (by simpa using len) s prior boundary)

/-! ## A row that begins a statement -/

/-- A row that begins an atomic statement writes only the statement's binding. -/
theorem begin_roots {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent}
    (boundary : d.boundary pre u prior) : ∀ r, r ≠ .binding d.f.act n → u.root? r = d.m.store.root? r := by
  intro r ne
  have first : d.snapshot 0 = some d.m.store :=
    (RowPrefix.entry (r := d.st.reach) (start := d.start) (initial := d.m.store)).storeBefore
  have le : (d.captures pre).accesses ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨tail, whole⟩ := boundary.1
    rw [d.toRowRun.access_count, ← whole, (d.capturePositions pre).2.2.2 tail, List.length_append,
      ← (d.capturePositions pre).2.1]
    exact Nat.le_add_right _ _
  have result := RowBinding.root_interval d (root := r) first (by rw [Nat.zero_add]; exact le) (fun y _ _ => by
    by_cases read : y.access.kind = .read
    · rw [y.advance.read_store read]
    · obtain ⟨place, _⟩ := begin_write d only y read
      rcases RowKept.edit_of_advance y.advance with same | ⟨_, edit, _⟩
      · rw [same]
      · rcases edit with same | ⟨v, put⟩
        · rw [same]
        · rw [place] at put
          have eq := (Store.put_root y.before (.binding d.f.act n) v).symm.trans put
          rw [← Option.some.inj eq, Store.root?_setRoot_other _ _ ne])
  rw [Nat.zero_add, ((rowPrefixCorrespondence C P Ty d).2.1 pre u prior boundary).2.2.2.1, Option.map_some,
    Option.some.injEq] at result
  exact result

/-- On entry to a begin no valid reference depends on a key set in state
(`atomicSelectors`) [PRE-1, WAIT-1]. -/
theorem begin_stateless {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {h : Holder Ty} (mem : h ∈ d.input.holders)
    (valid : h.invalid = none) {held : Held} (root : d.m.store.root? (.binding d.f.act h.name) = some held) {q : Place}
    (hq : q ∈ held.selectors) (o : ObjId) : q.root ≠ .state o := by
  intro inState
  have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
  have sources := ((d.toRowRun.asWhole begins).outside_state d.reached).2
  simp only [atomicSelectors, Bool.and_eq_true] at sources
  have all := sources.1
  rw [begins, Bool.not_true, Bool.false_or] at all
  have one := List.all_eq_true.mp all h mem
  simp only [valid, root, Option.isSome_none, Bool.false_or, Option.all_some] at one
  have each := List.all_eq_true.mp (show held.selectors.all _ = true from one) q hq
  simp [inState] at each

/-- The binding of a statement a row begins is the program's, not an entry
value's. -/
theorem begin_entry {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) (y : String) :
    Root.binding d.f.act (entryName y) ≠ .binding d.f.act n := by
  intro eq
  have user := binder_user (d := d.toRowRun) only
  rw [← (Root.binding.inj eq).2, Creation.entry_machine] at user
  cases user

/-- A begin keeps what each location selects a key set or a handle of a valid
reference by: none lies in state, and only the statement's binding changes. -/
theorem begin_reads {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) (wf : rangesWellFormed d.m.store = true) {u : Store}
    (roots : ∀ r, r ≠ .binding d.f.act n → u.root? r = d.m.store.root? r) {h : Holder Ty}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) {held : Held}
    (root : d.m.store.root? (.binding d.f.act h.name) = some held) {q : Place} (hq : q ∈ held.selectors)
    {v : Valuation} {k : Loc Ty}
    (reads : Reads d.R.tc v d.m.store (d.R.rootTy d.st.frames d.m.store) d.f.act G q k) :
    Reads d.R.tc v u (d.R.rootTy d.st.frames u) d.f.act G q k ∧
      RowEdit.addressTy d.R.tc u (d.R.rootTy d.st.frames u) q =
        RowEdit.addressTy d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) q ∧
      u.get? q = d.m.store.get? q := by
  have stateless := begin_stateless only mem valid root hq
  obtain ⟨T, address, _⟩ := RowKeyEdits.reads_typed reads
  have nf : q.root.isFrozen = false := RowEdit.ClosedTypes.outside (fun _ => rfl) address
  obtain ⟨T0, typed, _⟩ := Option.bind_eq_some_iff.mp address
  have ne : q.root ≠ .binding d.f.act n := by
    intro eq
    rw [eq, binder_untyped (d := d.toRowRun) (binder_mem (d := d.toRowRun) only)] at typed
    cases typed
  have types := rootTy_off_state d.R d.st.frames d.m.store u stateless
  obtain ⟨z, start, lies⟩ := known_start (RowKeyEdits.deref_free reads.known) (fun _ hz => start_rooted wf hz)
    reads.selects (q0 := q) (.inl (List.mem_singleton_self q))
  have lies := lies q (.inl (List.mem_singleton_self q)) nf
  refine ⟨RowKeyEdits.reads_on wf nf (roots _ ne) types ?_ reads, ?_, RowTail.get_congr (roots _ ne)⟩
  · cases hr : k.known.root with
    | binding x => rfl
    | constant c => rfl
    | refParam y => simp only [rootSel, roots _ (begin_entry only y)]
    | state y =>
      exfalso
      rw [hr] at start
      simp only [rootSel] at start
      split at start
      · cases start
        exact stateless _ lies
      · cases start
  · exact RowTail.addressTy_congr (roots _ ne) types

/-- A begin keeps the location that leads a valid reference into a frozen
value. -/
theorem begin_frozen {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) (wf : rangesWellFormed d.m.store = true) {u : Store}
    (roots : ∀ r, r ≠ .binding d.f.act n → u.root? r = d.m.store.root? r) {h : Holder Ty}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) {held : Held}
    (root : d.m.store.root? (.binding d.f.act h.name) = some held)
    (old : FrozenAt d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G h held) :
    FrozenAt d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) d.b d.f.act G h held := by
  have good := RowEdit.prefix_good (d := d.toRowRun) List.nil_prefix
  rw [show (d.captures []).input = d.input from (d.capturePositions []).2.2.1] at good
  refine FrozenBindings.frozenAt_kept wf (fun x => roots _ (by simp)) (fun name => ?_)
    (fun l hl at' => (good.holders.paths h mem l hl).known _ at' rfl)
    (fun k _ _ q hq reads handle => ?_) old
  · simp only [rootSel, roots _ (begin_entry only name)]
  · obtain ⟨after, same, value⟩ := begin_reads only wf roots mem valid root hq reads
    exact ⟨after, by rw [same]; exact handle, value⟩

/-! ## A write -/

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
    cases WriteSource.write_origin d x writes with
    | own y own =>
      rw [own] at root
      simp [outsideAct, root] at outside
    | entry e he cat p hp covers =>
      have miss := rows e he cat p hp
      rw [ov_covers_trans covers hit] at miss
      cases miss
    | statement y binder o inState bound =>
      obtain ⟨⟨name, t, mode⟩, hparam, held, get, mem⟩ := entry
      have apart := d.apart name t mode held q o hparam get (.inr mem) (root.trans inState)
      have no := List.all_eq_true.mp apart y binder
      obtain ⟨ks, bound⟩ := bound
      simp [bound] at no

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
      have claims : ∀ a value, RowEvent.access a value ∈ y.added → a.claim = true →
          (value.bind Held.targets).isNone = true := by
        exact fun a value inside => d.claims a value (y.made inside)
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

/-- A place whose root has no type covers no key set a location selects. -/
theorem untyped_apart {s : Store} {a q : Place} {ks : List (Loc Ty)}
    (untyped : d.R.rootTy d.st.frames s a.root = none) (dep : Has (Selects d G s q) ks) :
    a.covers q = false := by
  obtain ⟨k, _, _, v, _, reads⟩ := dep
  obtain ⟨t, typed, _⟩ := RowKeyEdits.reads_typed (reads_iff.mp reads)
  exact RowKeyEdits.untyped_misses untyped typed

/-- An access that writes covers no handle in a frozen value, which no access
writes. -/
theorem frozen_apart (x : RowAccess d.toRowRun) (read : x.access.kind ≠ .read) {q : Place}
    (frozen : q.root.isFrozen = true) : x.access.place.covers q = false := by
  cases hit : x.access.place.covers q with
  | false => rfl
  | true =>
    have root := ov_frozen_covers hit
    rw [x.unfrozen read, frozen] at root
    cases root

end

/-! ## The statements -/

/-- An access that writes covers no key set a reference that survives it
depends on. -/
theorem rowSelectorsApart : RowSelectorsApart := by
  intro C P Ty _ _ d x h held _ survives free holds writes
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
    rcases (shared.2.1 h member valid held ((roots _).symm.trans holds)).1 q hq with frozen | entry | dep
    · exact frozen_apart x read frozen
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
    have le : left.length ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
      rw [inside, List.length_append, List.length_cons]
      omega
    have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
      rw [← count]
      exact x.path.storeBefore
    obtain ⟨ref, held0, _, stored, _⟩ := witnessed_held (atBoundary h hc.1 hc.2.1)
    have now := held_kept events boundary ref (by rw [unwritten]; simp) stored _ le x.before snap
    obtain rfl : held = held0 := Option.some.inj (holds.symm.trans now)
    rcases (keyedAt pre s prior boundary h hc.1 hc.2.1 held stored).1 q hq with
      frozen | entry | ⟨k, hk, state, v, vals, reads⟩
    · exact frozen_apart x read frozen
    · exact entry_apart d shared.2.2 x writes entry
    · have start := reads_iff.mp reads
      exact (RowKeyEdits.access_keeps events boundary atBoundary inside count
        (walk (begin_obligations d G) events boundary atBoundary left.length le x.before snap) hc hk state vals
        start (RowKeyEdits.event_keeps events boundary atBoundary hc hk state vals start notBegin _ le x.before
          snap).1 read notBegin).1
  · have bound : e.boundRefs ≠ [] := by
      intro empty
      apply unwritten
      unfold refWrites
      rw [empty]
      cases e with
      | atomicBegin n p g => exact (notBegin n p g rfl).elim
      | _ => rfl
    obtain ⟨_, held0, _, stored, targets⟩ := witnessed_held (witnesses _ _ _ cut h member' valid)
    have now := held_before x cut htail unbound free stored targets
    obtain rfl : held = held0 := Option.some.inj (holds.symm.trans now)
    rcases (keyedAt _ _ _ cut h member' valid held stored).1 q hq with frozen | entry | dep
    · exact frozen_apart x read frozen
    · exact entry_apart d shared.2.2 x writes entry
    · exact untyped_apart (bound_place atEvent facts nonread bound u) dep

/-- At every event boundary of a row, a location leads each valid reference
into a frozen value. -/
theorem rowFrozenLocated : RowFrozenLocated := by
  intro C P Ty _ _ d pre s prior boundary h member valid held root inside ref
  obtain ⟨G, shared⟩ := d.shared
  have strip : FrozenAt d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G h held →
      ∃ l ∈ h.targets,
        locHolds d.R.tc (d.R.val d.m d.f) s d.f.act l (held.targets.getD []) held.base = true :=
    fun ⟨l, hl, holds, _⟩ => ⟨l, hl, holds⟩
  by_cases opens : ∃ e ∈ d.node.evs, ∃ n p g, e = .atomicBegin n p g
  · obtain ⟨_, he, n, p, g, rfl⟩ := opens
    have only := d.toRowRun.atomic_only he
    obtain ⟨s0, prior0, first⟩ := (rowPrefixCorrespondence C P Ty d).1 [] List.nil_prefix
    obtain rfl := start_store first
    have wf := RowBinding.boundary_ranges first
    have roots := begin_roots only boundary
    have earlier : h ∈ d.input.holders ∧ d.m.store.root? (.binding d.f.act h.name) = some held := by
      rcases List.eq_nil_or_concat pre with rfl | ⟨init, e, rfl⟩
      · rw [(d.capturePositions []).2.2.1] at member
        exact ⟨member, by rw [← start_store boundary]; exact root⟩
      · rw [List.concat_eq_append] at boundary member
        obtain ⟨rest, whole⟩ := boundary.1
        have events : d.node.evs = init ++ e :: rest := whole.symm.trans (by simp)
        rw [only] at events
        obtain rfl : init = [] := by
          cases init with
          | nil => rfl
          | cons a as => simp at events
        obtain ⟨rfl, rfl⟩ : Ev.atomicBegin n p g = e ∧ [] = rest := by simpa using events
        have all : ([] ++ [Ev.atomicBegin n p g] : List (Ev Ty)) = d.node.evs := by rw [only]; rfl
        rw [all] at boundary member
        have same : s = d.store := by
          have here := ((rowPrefixCorrespondence C P Ty d).2.1 _ _ _ boundary).2.2.2.1
          have last := ((rowPrefixCorrespondence C P Ty d).2.1 _ _ _ d.toRowRun.finalBoundary).2.2.2.1
          exact Option.some.inj (here.symm.trans last)
        by_cases named : h.name = n
        · obtain ⟨o, _, stored, _⟩ := begin_state_type d only
          rw [named, same, stored] at root
          cases root
          cases inside
        · refine ⟨?_, (roots _ fun eq => named (Root.binding.inj eq).2).symm.trans root⟩
          rw [(d.capturePositions d.node.evs).2.2.1, only] at member
          exact EntryHolder.earlier_of_unbound (h := h) (input := d.input) d.context [.atomicBegin n p g]
            (by simpa [refWrites, Ev.boundRefs] using named) valid member
    exact strip (begin_frozen only wf roots earlier.1 valid earlier.2
      ((shared.2.1 h earlier.1 valid held earlier.2).2 inside ref))
  · have noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard :=
      fun e he n p g eq => opens ⟨e, he, n, p, g, eq⟩
    exact strip ((boundaries_keyed d shared noBegin pre s prior boundary h member valid held root).2 inside ref)

end Kernel.RowKeySets
