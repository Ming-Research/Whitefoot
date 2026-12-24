import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.RowEdit

/-!
# Part L4, block D, part 5c4c1. Positions in a realized row

The event fold advances once per event. Its access count advances once
per machine instruction, as does the count in the trace, where an
instruction may also add a binding record. A cut keeps both records.
-/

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
  have after := (RowPrefix.step x.path x.advance).storeBefore
  rw [advance_count x.prior x.advance] at after
  exact after

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Retain every preceding witness. The new instruction supplies the
witness at the old count, including the rest of this same execution. -/
theorem RowRun.access_at (d : RowRun C P Ty) :
    ∀ i, i < (RowEvent.accesses d.events).length →
      ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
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
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s prior ∧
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
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc →
      (RowEvent.accesses acc).length = n → Q s := by
  intro n
  induction n with
  | zero =>
    intro _ row s acc path hn
    have same := path.same_cut d.f.point
      (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act)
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

private theorem enabled_check {α : Type} {xs : List α} {p : α → Bool} {b : Bool} {x : α}
    (check : (!xs.any p || b) = true) (mem : x ∈ xs) (hit : p x = true) : b = true := by
  have active : xs.any p = true := List.any_eq_true.mpr ⟨x, mem, hit⟩
  rw [active, Bool.not_true, Bool.false_or] at check
  exact check

/-- The suffix is nonempty at every step through `pre`, even if
the event we are looking for is the last one. -/
private theorem selections_suffix (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (accs : List Access) (s : CaptureState Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty))
    (h : eventSelectionsMatch c val act before accs s.input s.index s.accesses (pre ++ e :: post) = true) :
    let a := pre.foldl (captureEvent c val act before) s
    eventSelectionsMatch c val act before accs a.input a.index a.accesses (e :: post) = true := by
  induction pre generalizing s with
  | nil => exact h
  | cons first pre ih =>
    rw [List.cons_append, eventSelectionsMatch.eq_def] at h
    have rest := (Bool.and_eq_true_iff.mp h).2
    have ne : (pre ++ e :: post).isEmpty = false := by cases pre <;> rfl
    rw [ne, Bool.false_or] at rest
    exact ih (captureEvent c val act before s first) rest

private theorem selections_at (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty)
    (post : List (Ev Ty)) (events : d.node.evs = pre ++ e :: post)
    (kind : e.checksSavedSelections = true) :
    let a := d.captures pre
    eventSelectionsMatch d.context (d.R.val d.m d.f) d.f.act d.snapshot (RowEvent.accesses d.events)
      a.input a.index a.accesses (e :: post) = true := by
  have check := (stepLeaves_parts d.stepChecks.2).eventSelections
  refine selections_suffix d.context (d.R.val d.m d.f) d.f.act d.snapshot (RowEvent.accesses d.events)
    ⟨d.input, 0, 0, []⟩ pre e post ?_
  rw [← events]
  have mem : e ∈ d.node.evs := by rw [events]; simp
  exact enabled_check check mem kind

private theorem same_access_places {accs : List Access} {i j : Nat}
    (ok : sameAccessPlace accs i j = true) :
    ∃ read write, accs[i]? = some read ∧ accs[j]? = some write ∧ read.place = write.place := by
  unfold sameAccessPlace at ok
  split at ok <;> try contradiction
  rename_i read write hr hw
  exact ⟨read, write, hr, hw, beq_iff_eq.mp ok⟩

theorem RowRun.preparation_positions (d : RowRun C P Ty) (pre : List (Ev Ty))
    (fn : Nat) (args : List (Arg Ty)) (writes : List (RPlace Ty)) (dest : Option String)
    (post : List (Ev Ty)) (events : d.node.evs = pre ++ .call fn args writes dest true :: post) :
    d.preparedAt pre fn args writes dest := by
  let a := d.captures pre
  let e := Ev.call fn args writes dest true
  let operands := args.flatMap fun
    | .own l => leafAccesses d.widths d.context a.input l
    | .ref p => resolveAccesses d.widths d.context a.input p
  let start := a.accesses + operands.length
  let stop := a.accesses + (evAccesses d.widths d.context a.input a.index e).length
  have finish : (d.captures (pre ++ [e])).accesses = stop := by
    unfold RowRun.captures capturesThrough
    rw [List.foldl_append]
    rfl
  have count : stop = start + args.length := by
    have suffix : evAccesses d.widths d.context a.input a.index e = operands ++
        (List.range args.length).map (fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩) :=
      rfl
    unfold stop start
    rw [suffix, List.length_append, List.length_map, List.length_range, Nat.add_assoc]
  have check := selections_at d pre e post events rfl
  dsimp only at check
  rw [eventSelectionsMatch] at check
  have ok := (Bool.and_eq_true_iff.mp check).1
  change (match d.snapshot (stop - args.length), d.snapshot stop with
    | some source, some prepared => preparedRefsMatch d.context (d.R.val d.m d.f) d.f.act args source prepared
    | _, _ => false) = true at ok
  rw [show stop - args.length = start by rw [count, Nat.add_sub_cancel]] at ok
  refine ⟨finish.trans count, ?_⟩
  split at ok <;> try contradiction
  rename_i source prepared hs hp
  exact ⟨source, prepared, hs, (congrArg d.snapshot finish).trans hp, ok⟩

/-- Each write uses the address read before either operand was written. -/
theorem RowRun.swap_positions (d : RowRun C P Ty) (pre : List (Ev Ty))
    (p q : RPlace Ty) (post : List (Ev Ty)) (events : d.node.evs = pre ++ .swap p q :: post) :
    let a := d.captures pre
    let first := a.accesses + (resolveAccesses d.widths d.context a.input p).length +
      (resolveAccesses d.widths d.context a.input q).length
    let accs := RowEvent.accesses d.events
    (∃ read write, accs[first]? = some read ∧ accs[first + 2]? = some write ∧ read.place = write.place) ∧
    (∃ read write, accs[first + 1]? = some read ∧ accs[first + 3]? = some write ∧ read.place = write.place) := by
  have check := selections_at d pre (.swap p q) post events rfl
  dsimp only at check
  rw [eventSelectionsMatch] at check
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
  exact ⟨same_access_places left, same_access_places right⟩

/-- A location of a take's operand holds the storage whose length the take
reads first, where a write may reach it. -/
theorem RowRun.take_position (d : RowRun C P Ty) (pre : List (Ev Ty))
    (p : RPlace Ty) (dest : String) (post : List (Ev Ty)) (events : d.node.evs = pre ++ .pop p dest :: post) :
    let a := d.captures pre
    let first := a.accesses + (resolveAccesses d.widths d.context a.input p).length
    ∃ now len, d.snapshot first = some now ∧ (RowEvent.accesses d.events)[first]? = some len ∧
      ∃ l ∈ resolve a.input p,
        l.stored d.R.tc (d.R.val d.m d.f) now d.f.act ⟨len.place.root, len.place.path.dropLast⟩ = true := by
  have check := selections_at d pre (.pop p dest) post events rfl
  dsimp only at check
  rw [eventSelectionsMatch] at check
  have ok := (Bool.and_eq_true_iff.mp check).1
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i now len hs hl
  obtain ⟨l, mem, stored⟩ := List.any_eq_true.mp ok
  exact ⟨now, len, hs, hl, l, mem, stored⟩

theorem rowPrefixPositions : RowPrefixPositions := by
  intro C P Ty _ _ d
  exact ⟨d.boundary_exists, d.position_of_boundary, fun x => x.positions,
    d.preparation_positions⟩

end Kernel
