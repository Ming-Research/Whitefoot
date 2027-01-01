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

/-- A cut of a successful row, with the particular instruction at that
ordinal and the continuation to the same outcome. Supplied rows have no
source node, so the evidence depends only on execution. -/
structure RowInstruction {P : Type} (reach : StrandReach) (start : Row P) (initial final : Store)
    (events : List RowEvent) (ctl : Control P) (i : Nat) (a : Access) where
  row : Row P
  before : Store
  prior : List RowEvent
  added : List RowEvent
  next : Row P
  after : Store
  path : RowPrefix reach start initial row before prior
  advance : RowAdvance reach row before a added next after
  rest : execRow reach next after (prior ++ added) = .ok final events ctl
  position : (RowEvent.accesses prior).length = i

namespace RowInstruction

variable {P : Type} {reach : StrandReach} {start : Row P} {initial final : Store}
  {events : List RowEvent} {ctl : Control P} {i : Nat} {a : Access}

theorem stores (x : RowInstruction reach start initial final events ctl i a) (point : P) :
    start.storeBefore reach point initial i = some x.before ∧
    start.storeBefore reach point initial (i + 1) = some x.after := by
  have after := (RowPrefix.step x.path x.advance).storeBefore (point := point)
  rw [advance_count _ x.advance, x.position] at after
  have before := x.path.storeBefore (point := point)
  rw [x.position] at before
  exact ⟨before, after⟩

/-- Retain earlier witnesses when appending one access. A binding record
does not advance the ordinal, and equal accesses retain distinct cuts. -/
theorem at_index (ok : execRow reach start initial [] = .ok final events ctl)
    (idx : (RowEvent.accesses events)[i]? = some a) :
    Nonempty (RowInstruction reach start initial final events ctl i a) := by
  suffices all : ∀ n b, (RowEvent.accesses events)[n]? = some b →
      Nonempty (RowInstruction reach start initial final events ctl n b) from all i a idx
  refine execRow_induction reach start initial final events ctl ok
    (fun _ es => ∀ n b, (RowEvent.accesses es)[n]? = some b →
      Nonempty (RowInstruction reach start initial final events ctl n b)) ?_ ?_
  · simp [RowEvent.accesses]
  · intro row s prior access added next t path step rest ih n b found
    rw [RowEvent.accesses_append, step.one_access] at found
    by_cases lt : n < (RowEvent.accesses prior).length
    · rw [List.getElem?_append_left lt] at found
      exact ih n b found
    have le := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right le] at found
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp found
    have eq : (RowEvent.accesses prior).length = n := by
      simp only [List.length_singleton] at h
      omega
    rw [eq, Nat.sub_self] at found
    have same : access = b := Option.some.inj found
    rw [← same]
    exact ⟨⟨row, s, prior, added, next, t, path, step, rest, eq⟩⟩

/-- Every boundary has a prefix and a continuation of this same run. -/
theorem cut (ok : execRow reach start initial [] = .ok final events ctl)
    (n : Nat) (le : n ≤ (RowEvent.accesses events).length) :
    ∃ s prior row, (RowEvent.accesses prior).length = n ∧
      RowPrefix reach start initial row s prior ∧
      execRow reach row s prior = .ok final events ctl := by
  cases n with
  | zero => exact ⟨initial, [], start, rfl, .entry, ok⟩
  | succ i =>
    obtain ⟨x⟩ := at_index ok (List.getElem?_eq_getElem (show i < (RowEvent.accesses events).length from le))
    refine ⟨x.after, x.prior ++ x.added, x.next, ?_, .step x.path x.advance, x.rest⟩
    rw [advance_count _ x.advance, x.position]

/-- The last boundary includes even a final consumption or unchanged claim. -/
theorem last_store (ok : execRow reach start initial [] = .ok final events ctl) (point : P) :
    start.storeBefore reach point initial (RowEvent.accesses events).length = some final := by
  refine execRow_induction reach start initial final events ctl ok
    (fun s es => start.storeBefore reach point initial (RowEvent.accesses es).length = some s)
    ?_ ?_
  · exact (RowPrefix.entry (r := reach) (start := start) (initial := initial)).storeBefore
  · intro row s prior access added next t path step _ _
    exact (RowPrefix.step path step).storeBefore

end RowInstruction

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem RowRun.access_at (d : RowRun C P Ty) :
    ∀ i, i < (RowEvent.accesses d.events).length →
      ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i := by
  intro i hi
  obtain ⟨x⟩ := RowInstruction.at_index d.result (List.getElem?_eq_getElem hi)
  exact ⟨⟨x.row, x.before, x.prior, _, x.added, x.next, x.after, x.path, x.advance, x.rest⟩, x.position⟩

/-- Cut just after the preceding instruction, including its possible
binding. This also works at the very end, where no next access exists. -/
theorem RowRun.cut (d : RowRun C P Ty) (n : Nat)
    (le : n ≤ (RowEvent.accesses d.events).length) :
    ∃ s prior row, (RowEvent.accesses prior).length = n ∧
      RowPrefix d.st.reach d.start d.m.store row s prior ∧
      execRow d.st.reach row s prior = .ok d.store d.events d.ctl :=
  RowInstruction.cut d.result n le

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
    obtain ⟨⟨mem, typed⟩, _⟩ := (Bool.and_eq_true_iff.mp held).imp_left Bool.and_eq_true_iff.mp
    have resolved := RowEdit.fresh_resolves he
    exact ⟨sel, resolved, List.contains_iff_mem.mp mem, he, typed⟩
  · cases held

/-- A read of a written place is at a place one of its locations could be
written at, or at the length of selected entries. -/
theorem RowAccess.read_source {d : RowRun C P Ty} (x : RowAccess d) {pre : List (Ev Ty)} {e : Ev Ty}
    {sa : SAccess Ty} (at' : x.atEvent pre e sa) {p : RPlace Ty} (hp : sa.place = some p)
    (read : x.access.kind = .read) :
    RowEdit.lengthPlace d.context.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = true ∨
      ∃ l ∈ sa.locs, l.stored d.context.tc (d.R.val d.m d.f) (formationStore d.m.store x.before d.f.act l.known.root)
        d.f.act x.access.place = true := by
  have held := (x.positions.2 pre e sa at').2.2.1
  simp only [accessHeld, hp] at held
  split at held
  · have source := (Bool.and_eq_true_iff.mp held).2
    simp only [read, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at source
    exact source
  · cases held

/-! ## Checks that relate two positions in an event -/

theorem rowPrefixPositions : RowPrefixPositions := by
  intro C P Ty _ _ d
  exact ⟨d.boundary_exists, d.position_of_boundary, fun x => x.positions⟩

end Kernel
