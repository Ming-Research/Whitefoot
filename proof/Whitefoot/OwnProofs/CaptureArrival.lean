module

public import Whitefoot.OwnProofs.CaptureRenewal
public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.EntryKeySets
public import Whitefoot.OwnProofs.RowLastBinding
public import Whitefoot.OwnProofs.CallEntry

/-! # Carrying the executed reference choices through ordinary joins -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

/-- The argument binding and its entry copy supply the initial choice for
each reference parameter of a newly entered frame. The path from that
copy has no projected operands, even if the argument is a range. -/
theorem choices_at_entry {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty}
    {act : ActId} {G : TargetMap} {b : Body Ty} {args : List (String × Held)}
    (bound : EntryBindings b s act args) (plain : ∀ x v, (x, v) ∈ args → v.intoFrozen = false) :
    RowBinding.Choices (fun h l => ∃ t v, (h.name, t, BindMode.ref) ∈ b.params ∧
      (h.name, v) ∈ args ∧ (entryName h.name, v) ∈ args ∧
      l = .path ⟨.refParam h.name, []⟩) tc val (bindArgs s act args) rt act G (entryState b) := by
  intro h member _
  obtain ⟨name, t, param, rfl⟩ := entry_holder member
  obtain ⟨v, arg, copy, reference⟩ := entry_pair bound.names bound.copies param
  obtain ⟨sel, ks, captured⟩ : ∃ sel ks, v = Sel.capture sel ks := by
    cases v with
    | owned => simp [Held.targets] at reference
    | ref p ks => exact ⟨.one p, ks, rfl⟩
    | range base es ks => exact ⟨.elems base es, ks, rfl⟩
  subst v
  refine ⟨_, List.mem_cons_self, ⟨t, _, param, arg, copy, rfl⟩, sel, ks, bound.lookup arg,
    (RowBinding.capture_frozen sel ks).symm.trans (plain _ _ arg), ?_⟩
  refine ⟨⟨?_, ?_, trivial⟩, rfl, trivial, trivial⟩
  · intro _ mem
    simp [Loc.known] at mem
  · have stored := bound.lookup copy
    cases sel <;>
      simp [locHolds, locSelects, Sel.capture, Sel.places, Sel.base?, Sel.matchesCapture, concretize,
        rootSel, stored, Loc.boundedAt, Loc.known, boundedIn, shapedAlong]

/-- An ordinary join keeps the actual incoming candidate without shortening. -/
def FromJoin (incoming : List (Holder Ty)) (x : Holder Ty) : Prop :=
  ∃ y ∈ incoming, y.name = x.name ∧ y.invalid = none ∧ y.targets ⊆ x.targets

private theorem fromJoinPair {left right : List (Holder Ty)} {x : Holder Ty}
    (h : FromJoin (joinHolders left right) x) : FromJoin left x ∧ FromJoin right x := by
  obtain ⟨g, gm, name, valid, keeps⟩ := h
  rcases List.mem_append.mp gm with gm | gm
  · obtain ⟨a, am, eq⟩ := List.mem_map.mp gm
    cases found : right.find? (·.name == a.name) with
    | none =>
      simp only [found] at eq
      subst g
      exact (Joins.unbound_invalid a valid).elim
    | some b =>
      simp only [found] at eq
      subst g
      have bn : b.name = a.name := by simpa using List.find?_some found
      have both : a.invalid = none ∧ b.invalid = none := by
        cases av : a.invalid <;> simp [mergeHolder, av] at valid ⊢
        exact valid
      exact ⟨⟨a, am, name, both.1, fun _ mem =>
        keeps (List.mem_eraseDups.mpr (List.mem_append.mpr (.inl mem)))⟩,
        ⟨b, List.mem_of_find?_eq_some found, bn.trans name, both.2, fun _ mem =>
          keeps (List.mem_eraseDups.mpr (List.mem_append.mpr (.inr mem)))⟩⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp gm
    exact (Joins.unbound_invalid a valid).elim

theorem from_join {edges : List (List (Holder Ty))} {picked : List (Holder Ty)} {x : Holder Ty}
    (predecessor : picked ∈ edges) (mem : x ∈ joinEdges edges) (valid : x.invalid = none) :
    ∃ y ∈ picked, y.name = x.name ∧ y.invalid = none ∧ y.targets ⊆ x.targets := by
  cases edges with
  | nil => simp at predecessor
  | cons first rest =>
    have h : FromJoin (rest.foldl joinHolders first) x := ⟨x, mem, rfl, valid, fun _ m => m⟩
    have all := Joins.fold_back (FromJoin · x) (FromJoin · x) (fun _ _ => fromJoinPair) h
    exact (List.mem_cons.mp predecessor).elim (fun eq => eq.symm ▸ all.1) (all.2 picked)

/-- An alias formed after a join can use the same typed choice as its
source on the executed edge. Its history names that predecessor. -/
theorem choices_at_join {tc : TypeCells Ty} {val : Valuation} {store : Store} {rt : Root → Option Ty}
    {act : ActId} {G : TargetMap} {incoming joined : AState Ty}
    {edges : List (List (Holder Ty))} {tracks : Holder Ty → Loc Ty → Prop}
    (predecessor : incoming.holders ∈ edges) (holders : joined.holders = joinEdges edges)
    (choices : RowBinding.Choices tracks tc val store rt act G incoming) :
    RowBinding.Choices
      (fun x l => ∃ y ∈ incoming.holders, y.name = x.name ∧ y.invalid = none ∧ tracks y l)
      tc val store rt act G joined := by
  intro x mem valid
  rw [holders] at mem
  obtain ⟨y, ym, name, live, keep⟩ := from_join predecessor mem valid
  obtain ⟨l, lm, history, sel, keys, held, outside, typed⟩ := choices y ym live
  exact ⟨l, keep lm, ⟨y, ym, name, live, history⟩, sel, keys, by simpa only [name] using held, outside, typed⟩

/-- A matched occurrence reads its written binding at this access's own
cut. A value of that binding at any other cut cannot supply this read. -/
theorem read_formation_operand {C P : Type} [Code C P] {d : RowContext C P Ty}
    (x : RowAccess d.toRowRun) {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {n : Nat}
    (event : x.atEvent pre e sa) (operand : sa ∈ symRead d.b (.at n)) :
    ∃ name held, (d.b.syms.find? (·.1 == .at n)).map Prod.snd = some name ∧
      x.access.kind = .read ∧ x.access.place = Place.binding d.f.act name ∧
      x.before.get? (Place.binding d.f.act name) = some held := by
  cases found : d.b.syms.find? (·.1 == .at n) with
  | none => simp [symRead, found] at operand
  | some binding =>
    obtain ⟨i, name⟩ := binding
    have same : sa = ⟨.read, [bindingLoc name], false, none, none⟩ := by
      simpa [symRead, found] using operand
    subst sa
    have matched := (x.positions.2 pre e _ event).2.1
    have read : x.access.kind = .read := (matched_kind matched).1
    have storage := matched_storage matched rfl
    simp only [List.any_cons, List.any_nil, Bool.or_false] at storage
    have place := RowOperands.bindingLoc_place (Bool.and_eq_true_iff.mp storage).1
    obtain ⟨held, actual⟩ := RowShape.advance_found x.advance (by rw [read]; decide)
    exact ⟨name, held, rfl, read, place, by simpa only [place] using actual⟩

/-- The occurrence's record uses the value found at the indicated access
of this row. This also distinguishes two reads of one binding separated
by a write. -/
theorem recorded_formation_operand {C P : Type} [Code C P] {d : RowContext C P Ty}
    (x : RowAccess d.toRowRun) {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {n : Nat}
    (event : x.atEvent pre e sa) (operand : sa ∈ symRead d.b (.at n)) :
    ∃ name held, (d.b.syms.find? (·.1 == .at n)).map Prod.snd = some name ∧
      x.access.kind = .read ∧ x.access.place = Place.binding d.f.act name ∧
      foundAt d.snapshot (RowEvent.accesses d.events) (RowEvent.accesses x.prior).length = some held := by
  obtain ⟨name, held, written, read, place, actual⟩ := read_formation_operand x event operand
  exact ⟨name, held, written, read, place, x.found.trans (place.symm ▸ actual)⟩

/-- The formation's own candidate satisfies the selection invariant at
the binding access when the places it formed are present. -/
theorem selection_at_binding {C P : Type} [Code C P] (d : RowContext C P Ty) (x : RowAccess d.toRowRun)
    (h : Holder Ty) (present : FormedPlacesPresentAt d x)
    {ts : List Place} {support : RefSupport} {sel : Sel} {l : Loc Ty}
    (bound : h.name ∈ d.node.evs.flatMap Ev.boundRefs)
    (record : .refBind (.binding d.f.act h.name) ts support ∈ x.added)
    (pick : recordSel ts support.base = some sel)
    (roots : ∀ q ∈ sel.places, q.root ≠ .binding d.f.act h.name)
    (known : RowSelection.Known d.R.tc (d.R.val d.m d.f) d.f.act x.after
      (d.R.rootTy d.st.frames x.after) d.b h ⟨sel.capture support.selectors, sel.places, l⟩) :
    RowSelected d.toRowRun h x.after (x.prior ++ x.added) ⟨sel.capture support.selectors, sel.places, l⟩ := by
  obtain ⟨targets, supportEq, places⟩ := RowLastBinding.capture_record pick
  have available := present h.name ts support (sel.capture support.selectors) bound record targets supportEq
  have write := RowBinding.recorded_write x.advance record pick
  have existsAt : sel.places.all x.after.placeExists = true := by
    apply List.all_eq_true.mpr
    intro q belongs
    rw [write, RowLastBinding.placeExists_setRoot_other _ _ _ (roots q belongs)]
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp available.1 q (places ▸ belongs))).1
  obtain ⟨root, placesHeld, member, holds, qualified, typedPath⟩ := known
  refine RowSelected.intro (d := d.toRowRun) root placesHeld member holds existsAt
    (x.valid_at_bind record) (RowLastBinding.holderTyped_of_held root qualified ?_)
    ?_ qualified typedPath
  · rw [RowLastBinding.capture_targets_getD]
    exact existsAt
  · intro outside
    have base := congrArg RefSupport.base supportEq
    have outside' : (ts.all (outsideAct d.f.act) && support.base.all (fun b => outsideAct d.f.act b.toPlace)) = true := by
      rw [← places, ← base]
      exact outside
    have same : ∀ q ∈ sel.places, x.after.get? q = x.before.get? q := by
      intro q belongs
      rw [write]
      exact RowLastBinding.get?_setRoot_other _ _ _ (roots q belongs)
    have sameKeys : ∀ q ∈ support.selectors, x.after.get? q = x.before.get? q := by
      intro q belongs
      rw [write]
      exact RowLastBinding.get?_setRoot_other _ _ _ (available.2.1 q belongs)
    exact (heldFits_capture_same same sameKeys
      (.of_all (RowEdit.frozen_root (RowEdit.advance_frozen x.advance)))).trans (available.2.2 outside')

/-- Carry this selection from its binding (or the row's entry) to a later
event boundary. The later accesses preserve its exact candidate and held
value, so a formation's history can stay attached to that candidate. -/
theorem selection_at_boundary {C P : Type} [Code C P] (d : RowContext C P Ty)
    {row : Row P} {store : Store} {past : List RowEvent}
    (start : RowPrefix d.st.reach d.start d.m.store row store past)
    {pre : List (Ev Ty)} {now : Store} {prior tail : List RowEvent}
    (cut : d.boundary pre now prior) {h : Holder Ty}
    (mem : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (records : prior = past ++ tail) (free : ¬ BindsRoot (.binding d.f.act h.name) tail)
    {w : RowSelection Ty} (chosen : RowSelected d.toRowRun h store past w) :
    RowSelected d.toRowRun h now prior w := by
  have low : (RowEvent.accesses past).length ≤ (RowEvent.accesses prior).length := by
    rw [records, RowEvent.accesses_append, List.length_append]
    exact Nat.le_add_right _ _
  have high : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨rest, whole⟩ := cut.1
    have more := RowShares.accesses_le d.toRowRun pre rest
    have count := (d.toRowRun.position_of_boundary _ _ _ cut).2.1
    rw [whole, (d.capturePositions d.node.evs).2.1, ← d.toRowRun.access_count, count] at more
    exact more
  obtain ⟨_, _, _, path, _⟩ := id cut
  refine RowBoundary.segment d.toRowRun (Q := fun s es => RowSelected d.toRowRun h s es w)
    start chosen path ?_ low high
  intro x lo hi selected
  obtain ⟨before, atBefore⟩ := RowPrefix.prefix_of_le d.f.point start x.path lo
  obtain ⟨after, atAfter⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step x.path x.advance) path
    (by rw [RowShares.added_count x]; omega)
  have split : tail = before ++ (x.added ++ after) := by
    have appended : past ++ tail = past ++ (before ++ (x.added ++ after)) := by
      rw [← records, ← atAfter, ← atBefore]
      simp only [List.append_assoc]
    exact List.append_cancel_left appended
  have freeAt : ¬ BindsRoot (.binding d.f.act h.name) x.added := by
    rintro ⟨ts, base, record⟩
    exact free ⟨ts, base, by rw [split]; simp [record]⟩
  have survives : x.SurvivesTo h := by
    refine ⟨pre, now, prior, cut, mem, valid, after, atAfter.symm, ?_⟩
    rintro ⟨ts, base, record⟩
    exact free ⟨ts, base, by rw [split]; simp [record]⟩
  have keep := (RowInvalidation.rowInvalidationSound C P Ty d x h w x.matched survives freeAt selected).keeps
    (RowKeySets.rowSelectorsApart C P Ty d x h w.held x.matched survives freeAt selected.root)
  exact rowSelectionKept C P Ty d x h w x.matched survives freeAt selected keep

section Event

variable {C P : Type} [Code C P]

/-- The rest of a batch writes only reference bindings. Its writes spare
the storage used to traverse the mapped suffix at the binding cut. -/
theorem bound_suffix (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    {s u : Store} {past later : List RowEvent} {G : TargetMap}
    {h : Holder Ty} {w : RowSelection Ty} (x : RowAccess d.toRowRun)
    (split : d.node.evs = pre ++ e :: post)
    (before : d.boundary pre s past) (after : d.boundary (pre ++ [e]) u later)
    (bound : h.name ∈ e.boundRefs)
    (lo : (d.captures pre).accesses ≤ (RowEvent.accesses x.prior).length)
    (hi : (RowEvent.accesses x.prior).length < (d.captures (pre ++ [e])).accesses)
    (member : h ∈ (d.captures (pre ++ [e])).input.holders)
    (wit : RowShares.WitnessIn d.toInput G x.after h w) :
    w.loc.typedBelow d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) G w.held = true := by
  have he : e ∈ d.node.evs := by simp [split]
  have unique := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
  obtain ⟨finish, _, during⟩ := RowBinding.binding_lookups (d := d.toInput) split bound before after d.toRowRun.source_records
  have start := during ((RowEvent.accesses x.prior).length + 1) x.after (Nat.le.step lo) hi x.snapshot_after
  have same : ∀ r, (∀ n ∈ e.boundRefs, r ≠ .binding d.f.act n) → u.root? r = x.after.root? r :=
    fun r away => (finish r away).trans (start r away).symm
  rw [RowBinding.root_types_kept (d := d.toInput) he unique same]
  refine RowShares.typedBelow_store (s := x.after) ?_
    (RowEdit.witness_resolved (d := d.toRowRun) after.1 member wit.1.2.2.1).2 wit.2
  intro r typed
  apply same
  intro n hm eq
  rw [eq, RowBinding.binding_untyped (d := d.toInput) he hm] at typed
  cases typed

/-- An atomic opening only installs the new state bindings. An older
selection uses none of those bindings and reaches no state root. -/
theorem atomic_kept (d : RowContext C P Ty) {n : String} {p : RPlace Ty} {g : AtomicHead Ty}
    {G : TargetMap} {h : Holder Ty} {w : RowSelection Ty} (x : RowAccess d.toRowRun)
    {sa : SAccess Ty} (only : d.node.evs = [.atomicBegin n p g])
    (here : x.atEvent [] (.atomicBegin n p g) sa) (write : x.access.kind ≠ .read)
    (mem : h ∈ d.input.holders) (valid : h.invalid = none)
    (fresh : h.name ∉ (Ev.atomicBegin n p g).begun)
    (wit : RowShares.WitnessIn d.toInput G x.before h w) : RowShares.WitnessIn d.toInput G x.after h w := by
  obtain ⟨⟨y, begun, place, _⟩, roots⟩ := RowShares.begin_write d.toInput only x write
  have good := RowEdit.prefix_good (d := d.toRowRun) List.nil_prefix
  rw [show (d.captures []).input = d.input from (d.capturePositions []).2.2.1] at good
  have paths := good.holders.paths h mem w.loc wit.1.2.2.1
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).2 [] _ sa here
  have wf : rangesWellFormed x.before = true := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  have user := RowShares.binder_user (d := d.toRowRun) only begun
  have binder := RowShares.binder_mem (d := d.toRowRun) only begun
  refine RowShares.witness_moved (ns := [y]) wit (RowEdit.known_outside wit.1 fun _ => rfl) paths.known paths.suffix wf ?_ ?_ ?_
    (fun z hz => List.mem_singleton.mp hz ▸ RowShares.binder_untyped (d := d.toRowRun) binder x.after)
    (fun eq => fresh (List.mem_singleton.mp eq ▸ begun)) ?_
  · intro q hq o
    have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
    exact atomicSources_holder ((d.toRowRun.asWhole begins).outside_state d.reached).1 begins mem valid
      ((roots _ fresh).symm.trans wit.1.1) hq o
  · intro r hr
    exact RowShares.rootTy_off_state d.R d.st.frames x.before x.after hr
  · intro r ne
    rcases RowKept.edit_of_advance x.advance with same | ⟨_, edit, _⟩
    · rw [same]
    · rcases edit with same | ⟨v, put⟩
      · rw [same]
      · rw [place] at put
        have eq := (Store.put_root x.before (.binding d.f.act y) v).symm.trans put
        rw [← Option.some.inj eq, Store.root?_setRoot_other _ _ (ne y (List.mem_singleton_self _))]
  · intro z eq
    have hm := Creation.entry_machine z
    rw [List.mem_singleton.mp eq, user] at hm
    cases hm

/-- Through an event the access proof keeps the particular
witness it was given, including the mapped part of a cover. -/
theorem kept_witness (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    {s u : Store} {past later : List RowEvent} {G : TargetMap}
    {h : Holder Ty} {w : RowSelection Ty}
    (split : d.node.evs = pre ++ e :: post)
    (before : d.boundary pre s past) (after : d.boundary (pre ++ [e]) u later)
    (all : RowShares.Witnessed d.toInput G s (d.captures pre).input)
    (carried : RowShares.Carried d.toInput pre e h) (wit : RowShares.WitnessIn d.toInput G s h w) :
    RowShares.WitnessIn d.toInput G u h w := by
  have snap := (d.toRowRun.position_of_boundary _ _ _ after).2.2.2.1
  rw [RowShares.accesses_event] at snap
  suffices keeps : ∀ k, k ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + k) = some t → RowShares.WitnessIn d.toInput G t h w from
    keeps _ (Nat.le_refl _) u snap
  intro k
  induction k with
  | zero =>
    intro _ t ht
    rw [Nat.add_zero] at ht
    obtain rfl : t = s := Option.some.inj
      (ht.symm.trans (d.toRowRun.position_of_boundary _ _ _ before).2.2.2.1)
    exact wit
  | succ k ih =>
    intro le t ht
    have total := RowShares.event_accesses_le (d := d.toInput) split
    obtain ⟨x, hx⟩ := d.toRowRun.access_at ((d.captures pre).accesses + k)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left le _) total)
    have atX : d.snapshot ((d.captures pre).accesses + k) = some x.before := by
      rw [← hx]
      exact x.path.storeBefore
    have next := x.snapshot_after
    rw [hx] at next
    rw [← Nat.add_assoc] at ht
    obtain rfl : t = x.after := Option.some.inj (ht.symm.trans next)
    have prev := ih (Nat.le_of_succ_le le) x.before atX
    by_cases read : x.access.kind = .read
    · rw [x.advance.read_store read]
      exact prev
    obtain ⟨left, sa, right, inside, len⟩ := RowShares.split_at
      (evAccesses d.widths d.context (d.captures pre).input pre.length e) k le
    have others := RowShares.walk (RowShares.begin_obligations d.toInput G) split before all k
      (Nat.le_of_succ_le le) x.before atX
    rw [← len] at others hx
    by_cases opens : ∃ n p g, e = .atomicBegin n p g
    · obtain ⟨n, p, g, rfl⟩ := opens
      obtain ⟨rfl, rfl, only⟩ := RowShares.begin_alone (d := d.toRowRun) split
      have member := carried.1
      rw [show (d.captures []).input = d.input from (d.capturePositions []).2.2.1] at member
      exact atomic_kept d x (sa := sa) only ⟨_, left, right, split, inside, hx⟩ read member carried.2.1
        (fun hit => carried.2.2.2 (List.mem_append_right _ hit)) prev
    exact (RowShares.access_edit (d := d.toInput) (x := x) split before all inside hx others
      (RowShares.passes_of_carried (d := d.toInput) split carried _) prev read (fun n p g eq => opens ⟨n, p, g, eq⟩)).2

/-- The candidate of this binding occurrence reaches the later event
boundary with its origin still attached. A projection uses the incoming
choices before the event, including before any earlier write in its batch. -/
theorem formed_choice_at_boundary (d : RowContext C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store}
    {prior later tail : List RowEvent}
    {G : TargetMap} {h : Holder Ty} {i : Nat} {ts : List Place} {support : RefSupport}
    (x : RowAccess d.toRowRun) (split : d.node.evs = pre ++ e :: post)
    (before : d.boundary pre s prior) (after : d.boundary (pre ++ [e]) u later)
    (shape : CaptureFresh.sourceShape d.b = true)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    {tracks : Holder Ty → Loc Ty → Prop}
    (choices : RowBinding.Choices tracks d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s)
      d.f.act G (d.captures pre).input)
    (member : h ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (slot : e.boundRefs[i]? = some h.name) (source : x.sourceAt pre e i h.name ts support)
    (present : FormedPlacesPresentAt d x)
    (mem : h ∈ (d.captures (pre ++ [e])).input.holders)
    (valid : h.invalid = none) (records : later = (x.prior ++ x.added) ++ tail)
    (free : ¬ BindsRoot (.binding d.f.act h.name) tail) :
    ∃ (p : RPlace Ty) (sel : Sel) (l : Loc Ty), e.formedPlace d.context h.name = some p ∧
      RowBinding.FromPath tracks d.context (d.captures pre).input p l ∧
      recordSel ts support.base = some sel ∧
      RowSelected d.toRowRun h u later ⟨sel.capture support.selectors, sel.places, l⟩ ∧
      l.typedBelow d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) G (sel.capture support.selectors) = true := by
  have forms := ((rowPrefixBindings C P Ty d).2 pre s prior before).2 e post split
  have unique := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running
  have bound := List.mem_of_getElem? slot
  have event : e ∈ d.node.evs := by simp [split]
  obtain ⟨p, sel, l, written, origin, pick, _, _, roots, witness⟩ :=
    RowBinding.chosen_witness_at (d := d.toInput) x before after forms d.toRowRun.source_records shared choices
      (fun _ => CaptureFresh.direct_place shape d.atWhole (d.within.subset event) bound) member bound slot source unique
  have formed := selection_at_binding d x h present (List.mem_flatMap.mpr ⟨e, event, bound⟩)
    (RowAccess.sourceAt_parts source).2.2 pick roots witness.1
  obtain ⟨lower, index, _⟩ := RowAccess.sourceAt_parts source
  have within := (List.getElem?_eq_some_iff.mp slot).1
  exact ⟨p, sel, l, written, origin, pick,
    selection_at_boundary d (RowPrefix.step x.path x.advance) after mem valid records free formed,
    bound_suffix d x split before after bound (by omega) (by omega) mem witness⟩

/-- The last write in this event determines the origin. All its ordinary
binders project from the same choices at the preceding cut. -/
inductive EventOrigin (d : RowDone C P Ty) (pre : List (Ev Ty)) (e : Ev Ty)
    (prior : Holder Ty → Loc Ty → Prop) (h : Holder Ty) : Loc Ty → Prop where
  | kept {l} : h ∈ (d.captures pre).input.holders → h.name ∉ e.boundRefs → h.name ∉ e.begun → prior h l →
      EventOrigin d pre e prior h l
  | atomic : h.name ∈ e.begun → EventOrigin d pre e prior h (.path ⟨.state h.name, []⟩)
  | formed {l p i ts support} (x : RowAccess d.toRowRun) :
      e.boundRefs[i]? = some h.name → x.sourceAt pre e i h.name ts support →
      e.formedPlace d.context h.name = some p →
      RowBinding.FromPath prior d.context (d.captures pre).input p l →
      EventOrigin d pre e prior h l

/-- A binder in this event contributes its write between these two cuts. -/
theorem not_bound (d : RowDone C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    {s u : Store} {past later tail : List RowEvent} {name : String}
    (split : d.node.evs = pre ++ e :: post)
    (cut : d.boundary pre s past) (after : d.boundary (pre ++ [e]) u later)
    (records : later = past ++ tail) (free : ¬ BindsRoot (.binding d.f.act name) tail) :
    name ∉ e.boundRefs := by
  intro bound
  obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp bound
  obtain ⟨x, ts, support, source⟩ := d.toRowRun.source_records.1 pre e post split i name slot
  obtain ⟨lower, index, record⟩ := RowAccess.sourceAt_parts source
  have within := (List.getElem?_eq_some_iff.mp slot).1
  have c0 := (d.toRowRun.position_of_boundary _ _ _ cut).2.1
  have c1 := (d.toRowRun.position_of_boundary _ _ _ after).2.1
  obtain ⟨_, _, _, path, _⟩ := cut
  obtain ⟨_, _, _, path', _⟩ := after
  obtain ⟨a, ha⟩ := RowPrefix.prefix_of_le d.f.point path x.path (by omega)
  obtain ⟨b, hb⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step x.path x.advance) path'
    (by rw [RowShares.added_count x]; omega)
  have parts : past ++ tail = past ++ (a ++ (x.added ++ b)) := by
    rw [← records, ← hb, ← ha]
    simp only [List.append_assoc]
  exact free ⟨ts, support, by rw [List.append_cancel_left parts]; simp [record]⟩

def Tracked (d : RowDone C P Ty) (G : TargetMap) (s : Store) (past : List RowEvent)
    (tracks : Holder Ty → Loc Ty → Prop) (h : Holder Ty) (w : RowSelection Ty) : Prop :=
  RowSelected d.toRowRun h s past w ∧ tracks h w.loc ∧
    w.loc.typedBelow d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) G w.held = true

theorem Tracked.witness {d : RowDone C P Ty} {G : TargetMap} {s : Store} {past : List RowEvent}
    {tracks : Holder Ty → Loc Ty → Prop} {h : Holder Ty} {w : RowSelection Ty}
    (tr : Tracked d G s past tracks h w) : RowShares.WitnessIn d.toRowContext.toInput G s h w :=
  ⟨⟨tr.1.root, tr.1.places, tr.1.member, tr.1.selection, tr.1.2⟩, tr.2.2⟩

omit [DecidableEq Ty] in
/-- The binding of an atomic statement holds a state. -/
private theorem atomic_state {act : ActId} {evs : List (Ev Ty)} {r : Root} {ts : List Place} {support : RefSupport}
    (h : atomicBindMatches act evs r ts support = true) : ∃ o, ts = [⟨.state o, []⟩] ∧ support = ⟨none, []⟩ := by
  unfold atomicBindMatches at h
  split at h
  · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    have empty := eq_of_beq (Bool.and_eq_true_iff.mp left).2
    split at right
    · exact ⟨_, rfl, empty⟩
    · cases right
  · cases h

theorem event_selections (d : RowDone C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} {s u : Store} {past later : List RowEvent}
    {tracks : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (split : d.node.evs = pre ++ e :: post)
    (cut : d.boundary pre s past) (after : d.boundary (pre ++ [e]) u later)
    (shape : CaptureFresh.sourceShape d.b = true)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (choices : RowBinding.Choices tracks d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s)
      d.f.act G (d.captures pre).input)
    (start : ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
      ∃ w, Tracked d G s past tracks h w) :
    ∀ h ∈ (d.captures (pre ++ [e])).input.holders, h.invalid = none →
      ∃ w, Tracked d G u later (EventOrigin d pre e tracks) h w := by
  intro h mem valid
  have c0 := (d.toRowRun.position_of_boundary _ _ _ cut).2.1
  have c1 := (d.toRowRun.position_of_boundary _ _ _ after).2.1
  have mono := RowShares.accesses_le d.toRowRun pre [e]
  have total := RowShares.accesses_le d.toRowRun (pre ++ [e]) post
  rw [show (pre ++ [e]) ++ post = d.node.evs by simp [split], (d.capturePositions d.node.evs).2.1,
    ← d.toRowRun.access_count] at total
  obtain ⟨_, _, _, path, _⟩ := id cut
  obtain ⟨_, _, _, path', _⟩ := id after
  suffices carries : ∀ tail, later = later ++ tail → ¬ BindsRoot (.binding d.f.act h.name) tail →
      ∃ w, Tracked d G u later (EventOrigin d pre e tracks) h w from
    carries [] (List.append_nil _).symm (by simp [BindsRoot])
  refine RowBoundary.segment d.toRowRun
    (Q := fun _ es => ∀ tail, later = es ++ tail → ¬ BindsRoot (.binding d.f.act h.name) tail →
      ∃ w, Tracked d G u later (EventOrigin d pre e tracks) h w)
    path ?_ path' ?_ (by omega) (by omega)
  · intro tail records free
    have before := RowBoundary.holder_before d.toRowContext.toInput split cut after mem valid records free
    obtain ⟨w, tr⟩ := start h before valid
    have selected := selection_at_boundary d.toRowContext path after mem valid records free tr.1
    by_cases opens : h.name ∈ e.begun
    · have started := opens
      obtain ⟨n, p, g, _, rfl, _⟩ := Ev.begin_of_begun opens
      obtain ⟨rfl, rfl, _⟩ := RowShares.begin_alone (d := d.toRowRun) split
      rw [(d.capturePositions ([] ++ [Ev.atomicBegin n p g])).2.2.1] at mem
      have targets := (RowBegins.begin_holder d.context d.input n p g).1 h mem opens
      have member := tr.1.member
      rw [targets] at member
      refine ⟨w, selected, ?_⟩
      rw [List.mem_singleton.mp member]
      exact ⟨.atomic started, rfl⟩
    have unbound := not_bound d split cut after records free
    refine ⟨w, selected, .kept before unbound opens tr.2.1, ?_⟩
    have all : RowShares.Witnessed d.toRowContext.toInput G s (d.captures pre).input := by
      intro g gm gv
      obtain ⟨v, pick⟩ := start g gm gv
      exact .inr ⟨v, pick.witness⟩
    rw [RowShares.input_append] at mem
    exact (kept_witness d.toRowContext split cut after all
      ⟨before, valid, mem, fun hit => (List.mem_append.mp hit).elim unbound opens⟩ tr.witness).2
  intro x lo hi earlier tail records free
  by_cases binds : BindsRoot (.binding d.f.act h.name) x.added
  · obtain ⟨ts, support, record⟩ := id binds
    rcases d.toRowRun.source_records.2 x _ ts support record with
      atomic | ⟨pre', e', post', i, name, split', slot, root, source⟩
    · obtain ⟨_, _, last, begun, root⟩ := atomicBindMatches_root atomic
      obtain rfl := (Root.binding.inj root).2
      obtain ⟨n, q, g, _, rfl, _⟩ := Ev.begin_of_begun begun
      have only := d.toRowRun.atomic_only (Ev.mem_of_getLast? last)
      have single : pre ++ e :: post = [.atomicBegin n q g] := split.symm.trans only
      cases pre with
      | cons a rest => simp at single
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj single
        have survives : x.SurvivesTo h := ⟨_, u, later, after, mem, valid, tail, records, free⟩
        obtain ⟨w, sel⟩ := (rowLastBinding C P Ty d x h x.matched survives binds).resolve_right (by
          rintro ⟨held, frozen⟩
          obtain ⟨o, rfl, rfl⟩ := atomic_state atomic
          have stored : x.after.root? (.binding d.f.act h.name) = some (.ref ⟨.state o, []⟩ []) := by
            rw [RowBinding.recorded_write x.advance record (sel := .one ⟨.state o, []⟩) rfl]
            exact Store.root?_setRoot_self ..
          have inside := frozen.inside
          rw [Option.some.inj (frozen.root.symm.trans stored)] at inside
          exact Bool.false_ne_true inside)
        have targets : h.targets = [.path ⟨.state h.name, []⟩] := by
          rw [(d.capturePositions ([] ++ [Ev.atomicBegin n q g])).2.2.1] at mem
          exact (RowBegins.begin_holder d.context d.input n q g).1 h mem begun
        have loc := sel.member
        rw [targets] at loc
        refine ⟨w, selection_at_boundary d.toRowContext (RowPrefix.step x.path x.advance)
          after mem valid records free sel, ?_⟩
        rw [List.mem_singleton.mp loc]
        exact ⟨.atomic begun, rfl⟩
    · have eq : h.name = name := by simpa using root
      subst name
      obtain ⟨lower, index, _⟩ := RowAccess.sourceAt_parts source
      have within := (List.getElem?_eq_some_iff.mp slot).1
      obtain ⟨samePre, sameEvent⟩ := RowFormedStep.event_unique d.toRowRun split split'
        (n := (RowEvent.accesses x.prior).length) (by omega) (by omega) (by omega) (by omega)
      subst pre'
      subst e'
      have member := mem
      rw [RowShares.input_append] at member
      obtain ⟨p, sel, l, written, origin, _, selected, below⟩ :=
        formed_choice_at_boundary d.toRowContext x split cut after shape shared choices member slot source
          (rowFormedPlacesPresent C P Ty d x) mem valid records free
      exact ⟨_, selected, .formed x slot source written origin, below⟩
  · apply earlier (x.added ++ tail) (records.trans (List.append_assoc _ _ _))
    rintro ⟨ts, support, record⟩
    rcases List.mem_append.mp record with here | later'
    · exact binds ⟨ts, support, here⟩
    · exact free ⟨ts, support, later'⟩

/-- Read the history backwards from a boundary. A projection follows
its parent's history before the event that wrote it. -/
def history (d : RowDone C P Ty) (entry : Holder Ty → Loc Ty → Prop) :
    List (Ev Ty) → Holder Ty → Loc Ty → Prop
  | [] => entry
  | e :: rev => EventOrigin d rev.reverse e (history d entry rev)

/-- Attach the incoming choice to the entry selection. Only the facts
about the held value are independent of which location was delivered. -/
theorem selected_entry (d : RowDone C P Ty) {G : TargetMap} {tracks : Holder Ty → Loc Ty → Prop}
    (choices : RowBinding.Choices tracks d.R.tc (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames d.m.store) d.f.act G d.input) :
    ∀ h ∈ d.input.holders, h.invalid = none →
      ∃ w, Tracked d G d.m.store [] tracks h w := by
  intro h mem valid
  obtain ⟨l, member, origin, sel, keys, stored, outside, typed⟩ := choices h mem valid
  obtain ⟨w, selected, _⟩ := (selected_on_entry d.toRowContext.toInput h mem valid).resolve_right (by
    rintro ⟨held, frozen, _⟩
    have inside := frozen.inside
    rw [Option.some.inj (frozen.root.symm.trans stored), RowBinding.capture_frozen, outside] at inside
    cases inside)
  have held := Option.some.inj (selected.root.symm.trans stored)
  have targets : (sel.capture keys).targets = some sel.places := by cases sel <;> rfl
  have base : (sel.capture keys).base = sel.base? := by cases sel <;> rfl
  have places := Option.some.inj (selected.places.symm.trans ((congrArg Held.targets held).trans targets))
  refine ⟨⟨w.held, w.targets, l⟩, ?_, origin, ?_⟩
  case refine_2 =>
    change l.typedBelow _ _ _ _ G w.held = true
    cases l with
    | path => rfl
    | cover anchor id tail _ =>
      obtain ⟨first, mapped, wf, out, walk, captured⟩ := typed.selection.mapped
      have suffix : basesTyped d.R.tc (d.R.val d.m d.f) d.m.store
          (d.R.rootTy d.st.frames d.m.store) (G id) tail = true := typed.suffix
      refine Bool.and_eq_true_iff.mpr ⟨?_, suffix⟩
      simp only [Loc.readsBelow, mapped, wf, walk, selected.places, Option.any_some, Bool.true_and]
      rw [places, held, base]
      exact captured
  refine RowSelected.intro selected.root selected.places member ?_ selected.existsAt selected.valid
    selected.typed selected.fits selected.2.1 typed.known
  change locHolds _ _ _ _ l w.targets w.held.base = true
  rw [places, held, base]
  exact typed.selection.holds

/-- Convert the selected location itself to a projection source. The
suffix is read from the target map only for a shortened path. -/
theorem projection_choices {tc : TypeCells Ty} {val : Valuation} {s : Store}
    {rt : Root → Option Ty} {act : ActId} {G : TargetMap} {a : AState Ty} {b : Body Ty}
    {tracks : Holder Ty → Loc Ty → Prop}
    (closed : RowEdit.ClosedTypes rt) (good : Joins.Good (fun _ => True) a)
    (selected : ∀ h ∈ a.holders, h.invalid = none →
      ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h ∧ tracks h w.loc) :
    RowBinding.Choices tracks tc val s rt act G a := by
  intro h mem valid
  obtain ⟨⟨value, targets, loc⟩, witness, origin⟩ := selected h mem valid
  have outside : value.intoFrozen = false := RowEdit.known_unfrozen witness.1 closed
  obtain ⟨⟨stored, foundTargets, member, holds, _, typed⟩, suffix⟩ := witness
  have paths := good.holders.paths h mem loc member
  obtain ⟨sel, keys, held, places, base⟩ :
      ∃ (sel : Sel) (keys : List Place), value = sel.capture keys ∧
        sel.places = targets ∧ sel.base? = value.base := by
    have found : value.targets = some targets := foundTargets
    cases eq : value with
    | owned => rw [eq] at found; cases found
    | ref q ks =>
      rw [eq] at found
      exact ⟨.one q, ks, rfl, Option.some.inj found, rfl⟩
    | range b es ks =>
      rw [eq] at found
      exact ⟨.elems b es, ks, rfl, Option.some.inj found, rfl⟩
  refine ⟨loc, member, origin, sel, keys, stored.trans (congrArg some held),
    (RowBinding.capture_frozen sel keys).symm.trans (held ▸ outside), ⟨⟨paths.1, ?_, ?_⟩, typed, paths.suffix, ?_⟩⟩
  · rw [places, base]
    exact holds
  · have reads := (Bool.and_eq_true_iff.mp suffix).1
    cases loc with
    | path => trivial
    | cover anchor id tail _ =>
      simp only [Loc.readsBelow] at reads
      cases map : G id with
      | none => simp [map] at reads
      | some start =>
        cases walk : stepsFrom tc val s start tail with
        | none => simp [map, walk] at reads
        | some out =>
          have found : value.targets = some targets := foundTargets
          simp only [map, walk, Bool.and_eq_true, found, Option.any_some] at reads
          exact ⟨start, map, reads.1, out, walk, by rw [places, base]; exact reads.2⟩
  · cases loc with
    | path => trivial
    | cover =>
      exact (Bool.and_eq_true_iff.mp suffix).2

theorem row_selections (d : RowDone C P Ty) {G : TargetMap} {entry : Holder Ty → Loc Ty → Prop}
    (shape : CaptureFresh.sourceShape d.b = true)
    (choices : RowBinding.Choices entry d.R.tc (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames d.m.store) d.f.act G d.input) :
    ∀ h ∈ d.output.holders, h.invalid = none →
      ∃ w, Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w := by
  have all : ∀ n (pre : List (Ev Ty)) s past, pre.length = n → d.boundary pre s past →
      ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
        ∃ w, Tracked d G s past (history d entry pre.reverse) h w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pre s past len cut
      rcases List.eq_nil_or_concat pre with rfl | ⟨ps, e, rfl⟩
      · obtain ⟨rfl, rfl⟩ := RowShape.start_cut (d := d.toRowContext.toInput) cut
        rw [show (d.captures []).input = d.input from (d.capturePositions []).2.2.1]
        exact selected_entry d choices
      rw [List.concat_eq_append] at len cut ⊢
      obtain ⟨post, whole⟩ := cut.1
      have split : d.node.evs = ps ++ e :: post := by rw [← whole]; simp
      obtain ⟨u, prior, before⟩ := d.toRowRun.boundary_exists ps ⟨e :: post, split.symm⟩
      have start := ih ps.length (by rw [← len]; simp) ps u prior rfl before
      have sources : RowBinding.Choices (history d entry ps.reverse) d.R.tc (d.R.val d.m d.f) u
          (d.R.rootTy d.st.frames u) d.f.act G (d.captures ps).input := by
        apply projection_choices (b := d.b) (fun _ => rfl) (RowEdit.prefix_good (d := d.toRowRun) before.1)
        intro h mem valid
        obtain ⟨w, tr⟩ := start h mem valid
        exact ⟨w, tr.witness, tr.2.1⟩
      have shared : RowShares.Witnessed d.toRowContext.toInput G u (d.captures ps).input := by
        intro h mem valid
        obtain ⟨w, tr⟩ := start h mem valid
        exact .inr ⟨w, tr.witness⟩
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
        history, List.reverse_reverse]
      exact event_selections d split before cut shape (RowShares.shared_of_witnesses shared) sources start
  have result := all _ _ _ _ rfl d.finalBoundary
  rw [(d.capturePositions d.node.evs).2.2.1, ← d.output_after] at result
  exact result

end Event

theorem converted_member {incoming : Holder Ty} {loc : Loc Ty} {name : String}
    {rb : List String} (k : Nat) (member : loc ∈ incoming.targets)
    (same : incoming.name = name) (rebound : name ∈ rb) :
    loc.atHeader k name ∈ (incoming.atHeader k rb).targets := by
  have convert : rb.contains incoming.name = true := by
    rw [same]
    exact List.contains_iff_mem.mpr rebound
  unfold Holder.atHeader
  rw [ite_eq_left convert, ← same]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨loc, member, rfl⟩)

/-- Supply renewal with the actual candidate from before conversion. The
settled header sees its converted location and may shorten it, while the
chosen path still carries the operand values of the edge that delivered it. -/
theorem delivered_after_conversion {tc : TypeCells Ty} {k : Nat} {rb : List String}
    {s : Store} {rt : Root → Option Ty} {act : ActId} {old : Valuation} {b : Body Ty}
    {incoming dest : Holder Ty} {picked : String → Option (Loc Ty)} {w : RowSelection Ty}
    (chosen : w.Known tc old act s rt b incoming) (resolved : Joins.Resolved w.loc)
    (name : incoming.name = dest.name) (rebound : dest.name ∈ rb)
    (hit : picked dest.name = some w.loc) (keep : Joins.Retains k (incoming.atHeader k rb) dest) :
    CaptureFresh.Delivered tc k s rt act old picked dest := by
  obtain ⟨held, targets, member, holds, _, typed⟩ := chosen
  have converted := converted_member k member name rebound
  exact ⟨w.loc, incoming.atHeader k rb, w.held, w.targets, hit,
    by simpa only [name] using held, targets, resolved, holds, typed, converted, keep⟩

/-- Read the locations from choices of this predecessor, indexed by the
holder's name at delivery. -/
def edgePick (incoming : AState Ty) (chosen : Holder Ty → Option (RowSelection Ty))
    (name : String) : Option (Loc Ty) :=
  ((incoming.holders.find? (·.name == name)).bind chosen).map RowSelection.loc

/-- A header transition can renew all rebound holders from one edge's
choices. The retention premise concerns the converted edge; the map
reads each location before conversion. -/
theorem renew_after_edge {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool}
    {b : Body Ty} {k : Nat} {incoming dest : AState Ty} {roots : SRoot → Prop}
    {s : Store} {rt : Root → Option Ty} {act : ActId} {old : Valuation}
    {reads : List (Nat × Nat)} {chosen : Holder Ty → Option (RowSelection Ty)}
    (ok : CaptureFresh.sourceShape b = true)
    (settled : (analyzeBody tc pr b).pass.ins[k]? = some (some dest))
    (comp : CaptureFresh.compatible b k reads = true)
    (wellFormed : Joins.Holders roots incoming.holders)
    (keeps : Joins.Carries k (incoming.holders.map (Holder.atHeader k (reboundAt b k))) dest.holders)
    (choices : ∀ h ∈ incoming.holders, h.invalid = none →
      ∃ w, chosen h = some w ∧ w.Known tc old act s rt b h) :
    let val := CaptureFresh.renew k (edgePick incoming chosen) reads old
    CapturesCarried tc (reboundAt b k) dest old val s act ∧
      CaptureFresh.HolderLayouts tc (reboundAt b k) dest val s rt act := by
  apply CaptureFresh.carried ok settled comp
  intro x mem valid rebound
  obtain ⟨converted, belongs, name, validBefore, keep⟩ := keeps x mem valid
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp belongs
  rw [Holder.atHeader_name] at name
  rw [Holder.atHeader_invalid] at validBefore
  obtain ⟨w, found, known⟩ := choices h hm validBefore
  have hit : edgePick incoming chosen x.name = some w.loc := by
    unfold edgePick
    rw [← name, wellFormed.lookup hm]
    simp [found]
  exact delivered_after_conversion known (wellFormed.paths h hm w.loc known.2.2.1).known name rebound hit keep

end Kernel.CaptureArrival
