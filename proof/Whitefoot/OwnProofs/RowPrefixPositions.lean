module

public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.OwnProofs.RowEdit

/-!
# Part L4, block D, part 5c4c1. Positions in a realized row

The event fold advances once per event. Its access count advances once
per machine instruction, as does the count in the trace, where an
instruction may also add a binding record. A cut keeps both records.
-/

@[expose] public section


namespace Kernel

/-! ## Machine cuts -/

/-- Equal access counts determine both the store and all records, even
if two different static event prefixes have that count. -/
theorem RowPrefix.same_cut {P : Type} {r : StrandReach} {start row row' : Row P}
    {initial s s' : Store} {es es' : List RowEvent} (point : P)
    (h : RowPrefix r start initial row s es) (h' : RowPrefix r start initial row' s' es')
    (hn : (RowEvent.accesses es).length = (RowEvent.accesses es').length) :
    s = s' ∧ es = es' := by
  have left := h.beforeAccess point 0
  rw [hn] at left
  have eq := left.symm.trans (h'.beforeAccess point 0)
  simp only [Row.beforeAccess, execRow, RowResult.ok.injEq] at eq
  exact ⟨eq.1, eq.2.1⟩

/-- Of two cuts of one row, the one with no more accesses is a prefix of the
other's records. -/
theorem RowPrefix.prefix_of_le {P : Type} {r : StrandReach} {start row row' : Row P}
    {initial s s' : Store} {es es' : List RowEvent} (point : P)
    (h : RowPrefix r start initial row s es) (h' : RowPrefix r start initial row' s' es')
    (le : (RowEvent.accesses es).length ≤ (RowEvent.accesses es').length) : es <+: es' := by
  revert le
  induction h' with
  | entry =>
    intro le
    have zero : (RowEvent.accesses es).length = (RowEvent.accesses ([] : List RowEvent)).length :=
      Nat.le_antisymm le (by simp [RowEvent.accesses])
    have same := (RowPrefix.same_cut point h .entry zero).2
    subst same
    exact List.prefix_refl _
  | @step row₁ s₁ acc a added next t path step ih =>
    intro le
    have count : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses acc).length + 1 := by
      have one := step.one_access
      unfold RowEvent.accesses at one ⊢
      rw [List.filterMap_append, one, List.length_append, List.length_singleton]
    by_cases eq : (RowEvent.accesses es).length = (RowEvent.accesses (acc ++ added)).length
    · have same := (RowPrefix.same_cut point h (.step path step) eq).2
      subst same
      exact List.prefix_refl _
    · exact (ih (by omega)).trans (List.prefix_append acc added)

private theorem advance_count {P : Type} {r : StrandReach} {row next : Row P}
    {s t : Store} {a : Access} {added : List RowEvent} (prior : List RowEvent)
    (step : RowAdvance r row s a added next t) :
    (RowEvent.accesses (prior ++ added)).length = (RowEvent.accesses prior).length + 1 := by
  have one := step.one_access
  unfold RowEvent.accesses at one ⊢
  rw [List.filterMap_append, one, List.length_append, List.length_singleton]

theorem RowAccess.snapshot_after {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowRun C P Ty}
    (x : RowAccess d) : d.snapshot ((RowEvent.accesses x.prior).length + 1) = some x.after := by
  have after := (RowPrefix.step x.path x.advance).storeBefore (point := d.f.point)
  rw [advance_count x.prior x.advance] at after
  exact after

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Retain every preceding witness. The new instruction supplies the
witness at the old count, including the rest of this same execution. -/
theorem RowRun.access_at (d : RowRun C P Ty) :
    ∀ i, i < (RowEvent.accesses d.events).length →
      ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun _ es => ∀ i, i < (RowEvent.accesses es).length →
      ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i) ?_ ?_
  · simp [RowEvent.accesses]
  · intro row s prior a added next t path step rest ih i hi
    rw [advance_count prior step] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact ih i lt
    · exact ⟨⟨row, s, prior, a, added, next, t, path, step, rest⟩, eq.symm⟩

/-- Cut just after the preceding instruction, including its possible
binding. This also works at the very end, where no next access exists. -/
theorem RowRun.cut (d : RowRun C P Ty) (n : Nat)
    (le : n ≤ (RowEvent.accesses d.events).length) :
    ∃ s prior row, (RowEvent.accesses prior).length = n ∧
      RowPrefix d.st.reach d.start d.m.store row s prior ∧
      execRow d.st.reach row s prior = .ok d.store d.events d.ctl := by
  cases n with
  | zero => exact ⟨d.m.store, [], _, rfl, .entry, d.result⟩
  | succ i =>
    obtain ⟨x, hi⟩ := d.access_at i le
    refine ⟨x.after, x.prior ++ x.added, x.next, ?_, .step x.path x.advance, x.rest⟩
    rw [advance_count _ x.advance, hi]

theorem RowRun.boundary_exists (d : RowRun C P Ty) (pre : List (Ev Ty))
    (hp : pre <+: d.node.evs) : ∃ s prior, d.boundary pre s prior := by
  obtain ⟨tail, ht⟩ := hp
  have le : (nodeAccesses d.widths d.context d.input pre).length ≤ (RowEvent.accesses d.events).length := by
    rw [d.access_count, ← ht, (d.capturePositions pre).2.2.2 tail, List.length_append]
    exact Nat.le_add_right _ _
  obtain ⟨s, prior, row, hn, path, rest⟩ := d.cut _ le
  exact ⟨s, prior, ⟨tail, ht⟩, hn, row, path, rest⟩

theorem RowRun.position_of_boundary (d : RowRun C P Ty) (pre : List (Ev Ty))
    (s : Store) (prior : List RowEvent) (h : d.boundary pre s prior) : d.prefixPosition pre s prior := by
  obtain ⟨_, count, row, path, _⟩ := h
  obtain ⟨hi, hn, hs, ha⟩ := d.capturePositions pre
  have same := hn.trans count.symm
  refine ⟨hi, same, hs, ?_, ?_, ?_⟩
  · rw [same]
    exact path.storeBefore
  · intro tail ht
    rw [ht, ha]
  · intro e he
    rw [hs, stateBeforeLast, he, show (pre ++ [e]).dropLast = pre by simp]

/-- What the store on entry satisfies and every access keeps holds at each
cut of the execution: the accesses before a cut are the row's own. -/
theorem RowRun.prefix_invariant (d : RowRun C P Ty) {Q : Store → Prop} (entry : Q d.m.store)
    (step : ∀ x : RowAccess d, Q x.before → Q x.after) :
    ∀ n, n ≤ (RowEvent.accesses d.events).length → ∀ {row : Row P} {s : Store} {acc : List RowEvent},
      RowPrefix d.st.reach d.start d.m.store row s acc →
      (RowEvent.accesses acc).length = n → Q s := by
  intro n
  induction n with
  | zero =>
    intro _ row s acc path hn
    have same := path.same_cut d.f.point
      (RowPrefix.entry (r := d.st.reach) (start := d.start)
        (initial := d.m.store)) (by simpa [RowEvent.accesses] using hn)
    rw [same.1]
    exact entry
  | succ n ih =>
    intro le row s acc path hn
    obtain ⟨x, hx⟩ := d.access_at n le
    have after := x.snapshot_after
    rw [hx] at after
    have here : d.snapshot (RowEvent.accesses acc).length = some s := path.storeBefore
    rw [hn] at here
    rw [Option.some.inj (here.symm.trans after)]
    exact step x (ih (Nat.le_of_succ_le le) x.path hx)

/-- What the store on entry satisfies and every access keeps holds at each
event boundary. -/
theorem RowRun.boundary_invariant (d : RowRun C P Ty) {Q : Store → Prop} (entry : Q d.m.store)
    (step : ∀ x : RowAccess d, Q x.before → Q x.after) {pre : List (Ev Ty)} {s : Store}
    {prior : List RowEvent} (cut : d.boundary pre s prior) : Q s := by
  obtain ⟨⟨tail, ht⟩, count, row, path, _⟩ := cut
  refine d.prefix_invariant entry step _ ?_ path rfl
  rw [count, d.access_count, ← ht, (d.capturePositions pre).2.2.2 tail, List.length_append]
  exact Nat.le_add_right _ _

/-! ## Every decomposition identifies the same static access -/

theorem RowAccess.static_at {d : RowRun C P Ty} {x : RowAccess d}
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} (h : x.atEvent pre e sa) :
    (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses x.prior).length]? = some sa := by
  obtain ⟨post, left, right, events, inside, count⟩ := h
  obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
  rw [events, splitAt, hi, nodeAccessesFrom, inside, count, hn]
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc, ← List.length_append, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self]
  rfl

theorem RowAccess.positions {d : RowRun C P Ty} (x : RowAccess d) :
    (∃ pre e sa, x.atEvent pre e sa) ∧ ∀ pre e sa, x.atEvent pre e sa → x.positionFacts sa := by
  obtain ⟨pre, e, post, left, sa, right, events, inside, count, matched, held⟩ := x.matched
  obtain ⟨_, hn, hs, _⟩ := d.capturePositions pre
  have here : x.atEvent pre e sa := by
    refine ⟨post, left, right, events, ?_, ?_⟩
    · rw [hs]
      exact inside
    · rw [hn]
      exact count
  refine ⟨⟨pre, e, sa, here⟩, ?_⟩
  intro pre' e' sa' there
  have eq := Option.some.inj ((RowAccess.static_at there).symm.trans (RowAccess.static_at here))
  subst sa'
  refine ⟨x.path.storeBefore, matched, held, ?_⟩
  intro p hp
  simp only [accessHeld, hp] at held
  split at held
  · rename_i sel he
    obtain ⟨mem, typed⟩ := heldAddressParts held
    have resolved := RowEdit.fresh_resolves he
    exact ⟨sel, resolved, List.contains_iff_mem.mp mem, he, typed⟩
  · cases held

/-- A read of a written place is at a place one of its locations could be
written at, at the length of selected entries, or at a place in a frozen value
one of its locations enters [SHARE-1]. -/
theorem RowAccess.read_source {d : RowRun C P Ty} (x : RowAccess d) {pre : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} (at' : x.atEvent pre e sa) {p : RPlace Ty} (hp : sa.place = some p)
    (read : x.access.kind = .read) :
    RowEdit.lengthPlace d.context.tc x.before (d.typesAfter x.before x.prior p) x.access.place = true ∨
      ∃ l ∈ sa.locs, l.stored d.context.tc (d.R.val d.m d.f) (formationStore d.m.store x.before d.f.act l.known.root)
          d.f.act x.access.place = true ∨
        ((x.access.place.root.isFrozen = true ∧ l.throughContent = true) ∧
          concretizesB d.context.tc (d.R.val d.m d.f) (formationStore d.m.store x.before d.f.act l.known.root)
            d.f.act l x.access.place = true) := by
  have held := (x.positions.2 pre e sa at').2.2.1
  simp only [accessHeld, hp] at held
  split at held
  · have source := (Bool.and_eq_true_iff.mp held).2
    simp only [read, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true] at source
    exact source
  · cases held

/-! ## Checks that relate two positions in an event -/

theorem rowPrefixPositions : RowPrefixPositions := by
  intro C P Ty _ _ d
  exact ⟨d.boundary_exists, d.position_of_boundary, fun x => x.positions⟩

end Kernel
