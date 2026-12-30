import Whitefoot.ConcurrencyProof.BorrowReplay
import Whitefoot.OwnProofs.OtherSteps

/-! # Binding ordinals across a replay insertion

Outside steps can bind their own references. Only a bind to the
particular root would replace the inherited reference. Row-local
bindings move with their row, including repeated equal values.
-/

namespace Kernel.FrozenBorrow

variable {P : Type} {r : Root} {pre extra tail : History}

def shifted (cut count i : Nat) := if i < cut then i else i + count

private def relocate (cut count : Nat) (x : Nat × List Place × RefSupport) :=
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

/-- Keep the original binding or shift the ordinal of the row-local
bind. Validity on the replayed history is a separate obligation. -/
theorem Binding.insert {ctx next : Context P} {read : Read} {loan : Loan}
    {bound : Nat} {es : List RowEvent} (old : Binding ctx read loan bound es)
    (frame : next.frame.act = ctx.frame.act)
    (prefix : history next es = pre ++ (extra ++ tail))
    (original : history ctx es = pre ++ tail)
    (size : (history next read.prior).size = (history ctx read.prior).size + extra.size)
    (away : ∀ e ∈ extra.toList, ∀ ts b, e.kind ≠ .refBind read.access.place.root ts b)
    (valid : refValid (history next es) read.access.place.root = true) :
    Binding next read loan (shifted pre.size extra.size bound) es := by
  obtain ⟨⟨name, root⟩, value, ⟨ts, targets, last⟩, low, high, _⟩ := old
  rw [original] at last
  refine ⟨⟨name, by rw [frame, root]⟩, value, ⟨ts, targets, ?_⟩, ?_, ?_, valid⟩
  · rw [prefix]
    exact lastInsert last away
  · unfold shifted
    split <;> omega
  · rw [size]
    unfold shifted
    split <;> omega

end Kernel.FrozenBorrow
