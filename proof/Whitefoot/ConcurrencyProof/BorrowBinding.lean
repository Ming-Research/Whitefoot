module

public import Whitefoot.ConcurrencyProof.BorrowReplay
public import Whitefoot.OwnProofs.OtherSteps

/-! # Binding ordinals across a replay insertion

Outside steps can bind their own references. Only a bind to the
particular root would replace the inherited reference. Row-local
bindings move with their row, including repeated equal values.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

variable {P : Type} {r : Root} {pre extra tail : History}

def shifted (cut count i : Nat) := if i < cut then i else i + count

def relocate (cut count : Nat) (x : Nat × List Place × RefSupport) :=
  (shifted cut count x.1, x.2)

private theorem lastSame (xs : List Event) (t : History)
    (away : ∀ e ∈ xs, ∀ ts base, e.kind ≠ .refBind r ts base) :
    lastBind (t ++ xs.toArray) r = lastBind t r := by
  induction xs generalizing t with
  | nil => simp
  | cons e xs ih =>
    rw [ConsumeKeeps.append_cons_toArray, ih _ (fun d hd => away d (List.mem_cons_of_mem _ hd)),
      Creation.last_push]
    split
    · rename_i q ts base kind
      split
      · rename_i eq
        have same : q = r := by simpa using eq
        subst q
        exact (away e List.mem_cons_self ts base kind).elim
      · rfl
    · rfl

private theorem lastSuffix (xs : List Event) (t u : History) {cut count : Nat}
    (le : cut ≤ t.size) (size : u.size = t.size + count)
    (same : lastBind u r = (lastBind t r).map (relocate cut count)) :
    lastBind (u ++ xs.toArray) r =
      (lastBind (t ++ xs.toArray) r).map (relocate cut count) := by
  induction xs generalizing t u with
  | nil => simpa using same
  | cons e xs ih =>
    rw [ConsumeKeeps.append_cons_toArray, ConsumeKeeps.append_cons_toArray]
    apply ih
    · simp only [Array.size_push]; omega
    · simp only [Array.size_push]; omega
    · rw [Creation.last_push, Creation.last_push]
      cases e.kind with
      | refBind q ts base =>
        by_cases eq : (q == r) = true
        · simp [eq, relocate, shifted, Nat.not_lt.mpr le, size]
        · simp [eq, same]
      | _ => exact same

theorem lastInsert {i : Nat} {ts : List Place} {base : RefSupport}
    (last : lastBind (pre ++ tail) r = some (i, ts, base))
    (away : ∀ e ∈ extra.toList, ∀ us b, e.kind ≠ .refBind r us b) :
    lastBind (pre ++ (extra ++ tail)) r = some (shifted pre.size extra.size i, ts, base) := by
  have unchanged : lastBind (pre ++ extra) r = lastBind pre r := by
    simpa using lastSame extra.toList pre away
  have same : lastBind (pre ++ extra) r =
      (lastBind pre r).map (relocate pre.size extra.size) := by
    rw [unchanged]
    cases h : lastBind pre r with
    | none => rfl
    | some x =>
      obtain ⟨j, us, b⟩ := x
      simp [relocate, shifted, OtherSteps.last_below h]
  obtain ⟨xs⟩ := tail
  have moved := lastSuffix (count := extra.size) xs pre (pre ++ extra) (Nat.le_refl _)
    (by rw [Array.size_append]) same
  rw [Array.append_assoc, last] at moved
  exact moved

private theorem atRight (a b : History) {i : Nat} (ge : a.size ≤ i) :
    (a ++ b)[i]? = b[i - a.size]? := by
  rw [← Array.getElem?_toList, Array.toList_append,
    List.getElem?_append_right (by simpa using ge), Array.length_toList, Array.getElem?_toList]

private theorem atLeft (a b : History) {i : Nat} (lt : i < a.size) :
    (a ++ b)[i]? = a[i]? := by
  refine getElem?_of_prefix ?_ lt
  rw [Array.toList_append]
  exact ⟨_, rfl⟩

/-- An insertion before a row-local bind cannot end that reference.
For an earlier bind check every inserted event against the original
targets, support, scope and state completion. -/
theorem validInsert {i : Nat} {ts : List Place} {base : RefSupport}
    (last : lastBind (pre ++ tail) r = some (i, ts, base))
    (valid : refValid (pre ++ tail) r = true)
    (away : ∀ e ∈ extra.toList, ∀ us b, e.kind ≠ .refBind r us b)
    (safe : i < pre.size → ∀ e ∈ extra.toList,
      OtherSteps.Spares r ts base e ∧ completesState r ts base e = false) :
    refValid (pre ++ (extra ++ tail)) r = true := by
  have moved := lastInsert last away
  simp only [refValid, refValidWith, last, moved, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_append, decide_eq_true_eq] at valid ⊢
  rintro k ⟨high, low⟩
  unfold shifted at low
  by_cases first : k < pre.size
  · have old := valid k ⟨by omega, by split at low <;> omega⟩
    rw [atLeft pre tail first] at old
    rw [atLeft pre (extra ++ tail) first]
    exact old
  rw [atRight pre _ (by omega : pre.size ≤ k)]
  by_cases middle : k - pre.size < extra.size
  · rw [atLeft extra _ middle]
    cases found : extra[k - pre.size]? with
    | none => rfl
    | some e =>
      have mem := List.mem_of_getElem? (show extra.toList[k - pre.size]? = some e by
        rw [Array.getElem?_toList, found])
      obtain ⟨spares, open_⟩ := safe (by split at low <;> omega) e mem
      simp only [survivesWith, open_, Bool.not_false, Bool.true_and]
      cases inv : invEvOf (fun _ => none) e (some (r, ts, base)) with
      | none => rfl
      | some ev =>
        obtain ⟨targets, support, scope⟩ := spares ev inv
        cases ev with
        | scopeEnd rs =>
          have out : rs.contains r = false := scope
          change (!(ts.any (invalidates machineRel (.scopeEnd rs))) &&
            !(base.endedBy (.scopeEnd rs)) && !(rs.contains r)) = true
          rw [targets, support, out]
          rfl
        | _ =>
          change (!(ts.any (invalidates machineRel _)) && !(base.endedBy _) && !false) = true
          rw [targets, support]
          rfl
  have old := valid (k - extra.size) ⟨by omega, by split at low <;> omega⟩
  rw [atRight extra _ (Nat.le_of_not_gt middle),
    show k - pre.size - extra.size = k - extra.size - pre.size by omega]
  rw [atRight pre _ (by omega : pre.size ≤ k - extra.size)] at old
  exact old

/-- The read is repeated in its own prefix store. Only its binding
root and result, not the whole store, must agree. -/
theorem Binding.insert {ctx next : Context P} {read replay : Read} {loan : Loan}
    {bound : Nat} {es es' : List RowEvent} (old : Binding ctx read loan bound es)
    (frame : next.frame.act = ctx.frame.act)
    (place : replay.access.place = read.access.place) (result : replay.result = read.result)
    (whole : history next es' = pre ++ (extra ++ tail))
    (original : history ctx es = pre ++ tail)
    (size : (history next replay.prior).size = (history ctx read.prior).size + extra.size)
    (away : ∀ e ∈ extra.toList, ∀ ts b, e.kind ≠ .refBind read.access.place.root ts b)
    (safe : bound < pre.size → ∀ ts, loan.value.targets = some ts → ∀ e ∈ extra.toList,
      OtherSteps.Spares read.access.place.root ts loan.value.support e ∧
        completesState read.access.place.root ts loan.value.support e = false) :
    Binding next replay loan (shifted pre.size extra.size bound) es' := by
  obtain ⟨⟨name, root⟩, value, ⟨ts, targets, last⟩, low, high, valid⟩ := old
  rw [original] at last valid
  refine ⟨⟨name, by rw [place, frame, root]⟩, result.trans value, ⟨ts, targets, ?_⟩, ?_, ?_, ?_⟩
  · rw [whole, place]
    exact lastInsert last away
  · unfold shifted
    split <;> omega
  · rw [size]
    unfold shifted
    split <;> omega
  · rw [whole, place]
    exact validInsert last valid away fun before => safe before ts targets

end Kernel.FrozenBorrow
