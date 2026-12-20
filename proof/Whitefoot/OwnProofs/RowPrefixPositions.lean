import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.RowEdit

/-!
# Part L4, block D, part 5c4c1. Positions in a realized row

The event fold advances once per event. Its access count advances once
per machine instruction, as does the count in the trace, where an
instruction may also add a binding record. A cut keeps both records.
-/

namespace Kernel

/-! ## The static fold -/

section
variable {Ty : Type} [DecidableEq Ty]

/-- Split the static accesses at the state and ordinal reached by the
capture fold, starting at any event and any initial access count. -/
theorem captureFold_positions (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (pre : List (Ev Ty)) :
    let a := pre.foldl (captureEvent c val act before) s
    a.index = s.index + pre.length ∧
    a.accesses = s.accesses + (nodeAccessesFrom c s.index s.input pre).length ∧
    a.input = pre.foldl (fun st e => (evStep c st e).1) s.input ∧
    ∀ tail, nodeAccessesFrom c s.index s.input (pre ++ tail) =
      nodeAccessesFrom c s.index s.input pre ++ nodeAccessesFrom c a.index a.input tail := by
  induction pre generalizing s with
  | nil => simp [nodeAccessesFrom]
  | cons e pre ih =>
    obtain ⟨hi, hn, hs, ha⟩ := ih (captureEvent c val act before s e)
    simp only [List.foldl_cons, List.length_cons, List.cons_append, nodeAccessesFrom,
      List.length_append]
    refine ⟨hi.trans ?_, hn.trans ?_, hs, ?_⟩
    · change s.index + 1 + pre.length = s.index + (pre.length + 1)
      omega
    · exact Nat.add_assoc _ _ _
    · intro tail
      rw [List.append_assoc]
      exact congrArg (fun xs => evAccesses c s.input s.index e ++ xs) (ha tail)

end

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

private theorem matched_length {Ty : Type} {tc : TypeCells Ty} {val : Valuation}
    {entry : Store} {before : Nat → Option Store} {act : ActId} {dest : List Place}
    {xs : List Access} {ys : List (SAccess Ty)}
    (h : accessesMatch tc val entry before act dest xs ys = true) : xs.length = ys.length := by
  induction xs generalizing before ys with
  | nil => cases ys <;> simp [accessesMatch] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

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

theorem RowRun.capturePositions (d : RowRun C P Ty) (pre : List (Ev Ty)) :
    let a := d.captures pre
    a.index = pre.length ∧ a.accesses = (nodeAccesses d.context d.input pre).length ∧
    a.input = pre.foldl (fun st e => (evStep d.context st e).1) d.input ∧
    ∀ tail, nodeAccesses d.context d.input (pre ++ tail) =
      nodeAccesses d.context d.input pre ++ nodeAccessesFrom d.context a.index a.input tail := by
  simpa only [Nat.zero_add, RowRun.captures, capturesThrough, nodeAccesses] using
    captureFold_positions d.context (d.R.val d.m d.f) d.f.act d.snapshot ⟨d.input, 0, 0, []⟩ pre

theorem RowRun.access_count (d : RowRun C P Ty) :
    (RowEvent.accesses d.events).length = (nodeAccesses d.context d.input d.node.evs).length := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  exact matched_length acts.1.2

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
  have le : (nodeAccesses d.context d.input pre).length ≤ (RowEvent.accesses d.events).length := by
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

/-! ## Every decomposition identifies the same static access -/

theorem RowAccess.static_at {d : RowRun C P Ty} {x : RowAccess d}
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} (h : x.atEvent pre e sa) :
    (nodeAccesses d.context d.input d.node.evs)[(RowEvent.accesses x.prior).length]? = some sa := by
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
    obtain ⟨mem, typed⟩ := Bool.and_eq_true_iff.mp held
    have resolved := RowEdit.fresh_resolves he
    exact ⟨sel, resolved, List.contains_iff_mem.mp mem, he, typed⟩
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
  have leaves := d.stepChecks.2
  simp only [stepLeaves, Bool.and_eq_true] at leaves
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨check, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := leaves
  refine selections_suffix d.context (d.R.val d.m d.f) d.f.act d.snapshot (RowEvent.accesses d.events)
    ⟨d.input, 0, 0, []⟩ pre e post ?_
  rw [← events]
  have mem : e ∈ d.node.evs := by rw [events]; simp
  exact enabled_check check.2 mem kind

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
    | .own l => leafAccesses d.context a.input l
    | .ref p => resolveAccesses d.context a.input p
  let start := a.accesses + operands.length
  let stop := a.accesses + (evAccesses d.context a.input a.index e).length
  have finish : (d.captures (pre ++ [e])).accesses = stop := by
    unfold RowRun.captures capturesThrough
    rw [List.foldl_append]
    rfl
  have count : stop = start + args.length := by
    have suffix : evAccesses d.context a.input a.index e = operands ++
        (List.range args.length).map (fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none⟩) :=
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

theorem RowRun.take_positions (d : RowRun C P Ty) (pre : List (Ev Ty))
    (p : RPlace Ty) (dest : String) (post : List (Ev Ty))
    (events : d.node.evs = pre ++ .pop p dest :: post) : d.takeAddresses pre p dest := by
  have check := selections_at d pre (.pop p dest) post events rfl
  dsimp only at check
  rw [eventSelectionsMatch] at check
  have ok := (Bool.and_eq_true_iff.mp check).1
  let a := d.captures pre
  let first := a.accesses + (resolveAccesses d.context a.input p).length
  let accs := RowEvent.accesses d.events
  change sameAccessPlace accs first (first + 5) = true at ok
  simp only [RowRun.takeAddresses, evAccesses, List.drop_append_length]
  exact ⟨rfl, rfl, same_access_places ok⟩

/-- Each write uses the address read before either operand was written. -/
theorem RowRun.swap_positions (d : RowRun C P Ty) (pre : List (Ev Ty))
    (p q : RPlace Ty) (post : List (Ev Ty)) (events : d.node.evs = pre ++ .swap p q :: post) :
    let a := d.captures pre
    let first := a.accesses + (resolveAccesses d.context a.input p).length +
      (resolveAccesses d.context a.input q).length
    let accs := RowEvent.accesses d.events
    (∃ read write, accs[first]? = some read ∧ accs[first + 2]? = some write ∧ read.place = write.place) ∧
    (∃ read write, accs[first + 1]? = some read ∧ accs[first + 3]? = some write ∧ read.place = write.place) := by
  have check := selections_at d pre (.swap p q) post events rfl
  dsimp only at check
  rw [eventSelectionsMatch] at check
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
  exact ⟨same_access_places left, same_access_places right⟩

theorem rowPrefixPositions : RowPrefixPositions := by
  intro C P Ty _ _ d
  exact ⟨d.boundary_exists, d.position_of_boundary, fun x => x.positions,
    d.preparation_positions, d.take_positions⟩

end Kernel
