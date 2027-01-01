module

public import Whitefoot.DescribeProof.Expressions.UpdateKept
public import Whitefoot.OwnProofs.ExchangeEvents
public import Whitefoot.OwnProofs.RowStops
public import Whitefoot.OwnProofs.EventSelections
public import Whitefoot.DescribeProof.Expressions.ExchangeSlots
public import Whitefoot.DescribeProof.OwnWriteHistory

/-!
# Incoming key sets at the first write of an exchange [EFF-5, OP-11]

The enclosing call compared the keys its arguments depend on. This says
nothing about a key set selected locally from the same map.
-/

@[expose] public section


namespace Kernel.EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}
  {pre post : List (Ev Ty)} {p q : RPlace Ty}

/-- At the cut after the operand reads, the next access is the first
write of this event. No survival of the second holder is needed. -/
theorem exchange_entry_missed (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length +
      ((lead d pre p q).length + 2))
    {a : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value)
    {key : Place} (entry : EntryKey d.m.store d.b d.f.act key) :
    a.place.covers key = false := by
  let left := lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]
  have shape : accs d pre (.swap p q) = left ++
      [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q] := by
    unfold left
    rw [List.append_assoc]
    rfl
  have size : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length := by
    unfold left
    rw [List.length_append]
    exact count
  have reads : ∀ s ∈ left, s.kind = .read := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact lead_reads s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> rfl
  obtain ⟨_, _, index, matched, _⟩ := d.next starts
  have here : (accs d pre (.swap p q))[left.length]? = some (itsAccess (d.after pre) .write p) := by
    rw [shape, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [size, node_at I.split (List.getElem?_eq_some_iff.mp here).1, here] at index
  obtain rfl := Option.some.inj index
  have mem : itsAccess (d.after pre) .write p ∈ accs d pre (.swap p q) := by rw [shape]; simp
  refine entry_missed I (reads_roots I shape size reads) mem (by simp) rfl
    (fun _ hm => I.good.resolve_root (fun n eq => ?_) hm) matched entry
  have named := I.typed.2 p (show p ∈ (Ev.swap p q).places from List.mem_cons_self)
  rcases named.root with ⟨_, hx⟩ | ⟨_, hx⟩ <;> rw [hx] at eq <;> cases eq

/-- Read the holder at the boundary of this swap. The same frame map
identifies every local dependency, including a selector inherited by a
copy. Only the entry alternative uses the call's comparison. -/
theorem exchange_selector_origin (I : Inside d pre post (.swap p q))
    {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none)
    {held : Held} (stored : I.s₁.root? (.binding d.f.act g.name) = some held) :
    selectorRootsLive I.s₁ held = true ∧ entryKeysApart d.m.store d.b d.f.act ∧
    ∃ G, ∀ key ∈ held.selectors, EntryKey d.m.store d.b d.f.act key ∨
      ∃ dep ∈ g.dependencies, RowKeySets.Selects I.S.row.toInput G I.s₁ key dep.selector := by
  have listed : g ∈ (I.S.row.captures pre).input.holders := by
    rw [I.S.state]
    exact mem
  obtain ⟨w, selected, keys, _⟩ := I.S.sound.selected g listed valid
  have root : I.s₁.root? (.binding d.f.act g.name) = some w.held := selected.root
  obtain rfl : held = w.held := Option.some.inj (stored.symm.trans root)
  obtain ⟨G, shared⟩ := I.S.row.shared
  have quiet : ∀ e ∈ I.S.row.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    rintro e he n p guard rfl
    have goes := I.S.goes _ he
    simp [Ev.endsStep] at goes
  exact ⟨keys.1, shared.2.2, G, RowKeySets.boundaries_keyed I.S.row.toInput shared quiet pre
    I.s₁ I.acc₁ I.S.row.finalBoundary g listed valid w.held root⟩

/-- No key set an argument depends on is in the activation the call began. -/
theorem entry_key_outside (I : Inside d pre post (.swap p q)) {key : Place} (entry : EntryKey d.m.store d.b d.f.act key) :
    outsideAct d.f.act key = true := by
  obtain ⟨_, shared⟩ := I.S.row.shared
  exact (shared.2.2 key entry).1

private theorem exchange_read_step (I : Inside d pre post (.swap p q))
    (plain : d.st.reach.redirect = []) {z : Place} {k : Held → Row P}
    (row : d.row = .read z k) {v : Held} (got : d.store.get? z = some v) :
    ∃ added, RowAdvance d.st.reach (.read z k) d.store
      { kind := .read, place := z } added (k v) d.store := by
  have goes := RowStops.part_goes partBoundariesHold laterAccessesDefined d I.headers I.named I.states
  rw [row] at goes
  obtain ⟨added, next, t, move⟩ : ∃ added next t, RowAdvance d.st.reach (.read z k) d.store
      { kind := .read, place := z.redirectBy d.st.reach.redirect } added next t := goes
  rw [plain] at move
  have actual : ∃ h, d.store.get? z = some h ∧ next = k h ∧ t = d.store := by
    cases move with
    | read _ _ read => exact ⟨_, read, rfl, rfl⟩
  obtain ⟨h, read, rfl, rfl⟩ := actual
  obtain rfl := Option.some.inj (read.symm.trans got)
  exact ⟨added, move⟩

/-- The two reads leave the very row that writes the captured values
in reverse order. Compare its first write with the keys of the same
activation, before either write can end a holder. -/
theorem exchange_entry_at_reads (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length)
    (plain : d.st.reach.redirect = []) {a b : Place} {next : Row P} (row : d.row = Row.exchange a b next)
    {x y : Held} (first : d.store.get? a = some x) (second : d.store.get? b = some y) :
    ∀ key, EntryKey d.m.store d.b d.f.act key → a.covers key = false := by
  let tail := fun u v : Held => Row.write a v (.write b u next)
  have start : d.row = .read a (fun u => .read b (tail u)) := row
  have path := d.path
  rw [start] at path
  obtain ⟨_, left⟩ := exchange_read_step I plain start first
  have path₁ := RowPrefix.step path left
  obtain ⟨_, right⟩ := exchange_read_step (I.recut path₁) plain
    (show (d.cut path₁).row = .read b (tail x) from rfl) second
  have path₂ := RowPrefix.step path₁ right
  have one : (d.cut path₁).made = d.made + 1 := AttemptsRealized.count_step d.events left
  have two : (d.cut path₂).made = (d.cut path₁).made + 1 :=
    AttemptsRealized.count_step (d.cut path₁).events right
  have atWrite : (d.cut path₂).made = (nodeAccesses d.widths d.context d.input pre).length +
      ((lead d pre p q).length + 2) := by rw [two, one, count]; omega
  have starts : (d.cut path₂).row.attempt (d.cut path₂).st.reach =
      .access { kind := .write, place := a } (some y) := by
    show Attempt.access { kind := .write, place := a.redirectBy d.st.reach.redirect } (some y) = _
    rw [plain]
    rfl
  exact fun _ entry => exchange_entry_missed (I.recut path₂) atWrite starts entry

/-- A binding in the symbolic arrival still names the same reference
in the row. Reads of a subplace cannot supply a range binding. -/
theorem exchange_bound_reference {u s : Store} (kept : KeepsComplete u s)
    {binding : Place} {held : Held} (stored : s.get? binding = some held)
    (refers : held.targets.isNone = false) :
    u.root? binding.root = some held :=
  kept.references _ _ (DescribeProof.OwnWriteHistory.holds_whole stored refers).2 refers

/-- A range that a root of the arrival's store holds is of slots of one place, since the
machine's store at the event boundary holds it too. -/
theorem exchange_root_slots (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length)
    {s : Store} (kept : KeepsComplete d.store s) {r : Root} {base : RunBase} {es ks : List Place}
    (stored : s.root? r = some (.range base es ks)) : DescribeProof.ExchangeSlots base.toPlace es := by
  have root := kept.references _ _ stored rfl
  rw [reads_roots I exchange_shape count lead_reads] at root
  have wf : rangesWellFormed I.s₁ = true := (Bool.and_eq_true_iff.mp (standing_ranges I).2).2
  exact DescribeProof.ExchangeSlots.stored wf root

/-- Recover the physical slots at the event boundary from the range
actually held at the reads. The path selects in the arrival store,
which may already have consumed other bindings. -/
theorem exchange_held_slots (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length)
    {s : Store} (kept : KeepsComplete d.store s) {binding : Place} {base : RunBase} {es ks : List Place}
    (stored : s.get? binding = some (.range base es ks))
    {σ : StateSetting} {idx : String → Option Int} {ty : σ.Ty} {path : SPath} {a b : Place}
    (sel : selectedPlace σ s idx ty (.range base es ks) path = some b)
    (safe : a.covers b = true → a = b) :
    DescribeProof.ExchangeSlots base.toPlace es ∧ ∀ x ∈ es, a.covers x = true → a = x := by
  have slots := exchange_root_slots I count kept (DescribeProof.OwnWriteHistory.holds_whole stored rfl).2
  exact ⟨slots, slots.selected sel safe⟩

/-- The holder can be inspected at the operand reads. Neither the
resolution lead nor those reads change its binding or a backing set.
Local dependencies still need a separate argument about the write. -/
theorem exchange_held_keys (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + (lead d pre p q).length)
    (plain : d.st.reach.redirect = []) {a b : Place} {next : Row P} (row : d.row = Row.exchange a b next)
    {x y : Held} (first : d.store.get? a = some x) (second : d.store.get? b = some y)
    {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none)
    {held : Held} (stored : d.store.root? (.binding d.f.act g.name) = some held) :
    selectorRootsLive d.store held = true ∧
    ∃ G, ∀ key ∈ held.selectors, (EntryKey d.m.store d.b d.f.act key ∧ a.covers key = false) ∨
      ∃ dep ∈ g.dependencies, RowKeySets.Selects I.S.row.toInput G I.s₁ key dep.selector := by
  have same := reads_roots I exchange_shape count lead_reads
  rw [same] at stored
  obtain ⟨live, _, G, sources⟩ := exchange_selector_origin I mem valid stored
  refine ⟨List.all_eq_true.2 fun key hk => ?_, G, fun key hk => ?_⟩
  · have found : d.store.get? key = I.s₁.get? key := by unfold Store.get?; rw [same]
    rw [found]
    exact List.all_eq_true.1 live key hk
  · rcases sources key hk with entry | dependency
    · exact .inl ⟨entry, exchange_entry_at_reads I count plain row first second key entry⟩
    · exact .inr dependency

end Kernel.EventCut
