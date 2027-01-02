module

public import Whitefoot.DescribeProof.Forms.HeldSlots

/-!
# What a row's records leave of a root (part L8, #2122)

Records that bind no reference into a root leave it unselected
(`unselected_records`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof OtherSteps

section Records

variable {P : Type} {X : Root}

/-- A reference bound to places apart from the root leaves it unselected. -/
theorem Unselected.bind {t : History} {x q : Root} {e : Event} {ts : List Place} {base : RefSupport}
    (un : Unselected t x) (kind : e.kind = .refBind q ts base)
    (away : ∀ p, p ∈ ts ∨ p ∈ base.places → p.root ≠ x) : Unselected (t.push e) x := by
  intro b i ts' base' last valid p mem
  rw [Creation.last_push, kind] at last
  dsimp only at last
  by_cases same : q = b
  · have yes : (q == b) = true := beq_iff_eq.2 same
    rw [ite_eq_left yes] at last
    injection last with eq
    injection eq with _ eq
    injection eq with targets support
    rw [← targets, ← support] at mem
    exact away p mem
  · have no : ¬ (q == b) = true := by simpa using same
    rw [ite_eq_right no] at last
    rw [valid_after_bind kind same] at valid
    exact un b i ts' base' last valid p mem

/-- Records that bind no reference into the root leave it unselected. -/
theorem unselected_records (m : Machine P) (s : StrandId) : ∀ (more : List RowEvent) {acc : List RowEvent},
    Unselected (m.emit s (acc.map RowEvent.toEvKind)).trace X →
    (∀ q ts base, RowEvent.refBind q ts base ∈ more → ∀ p, p ∈ ts ∨ p ∈ base.places → p.root ≠ X) →
    Unselected (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace X
  | [], acc, un, _ => by
    rw [List.append_nil]
    exact un
  | ev :: more, acc, un, away => by
    have one : Unselected (m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace X := by
      rcases trace_snoc m s acc ev with same | ⟨e, kind, eq⟩
      · rw [same]
        exact un
      · rw [eq]
        cases ev with
        | access a v =>
          refine un.push fun _ _ _ h => ?_
          rw [kind] at h
          cases h
        | refBind q ts base => exact un.bind kind (away q ts base List.mem_cons_self)
    have rest := unselected_records m s more one fun q ts base mem => away q ts base (List.mem_cons_of_mem _ mem)
    rw [List.append_assoc] at rest
    exact rest

end Records

/-- The machine after a row has the trace of the row's records. -/
theorem after_trace {P : Type} (m : Machine P) (s : StrandId) (store : Store) (events : List RowEvent) :
    (m.afterRow s store events).trace = (m.emit s (events.map RowEvent.toEvKind)).trace := by
  unfold Machine.afterRow
  rw [ExitSeparate.noteClaims_trace, emit_trace_store]

end Kernel.FormsProof
