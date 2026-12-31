module

public import Whitefoot.Interface.Relations

/-!
# What one more event changes of a history's bindings

A history gives a root's last binding and says whether its reference is still
valid. These lemmas say what one more event leaves of both, whatever step of a
machine gave the event. The proofs of the steps use them, and so does the proof
that a digest answers as its trace does (`ValidityDigestProof.lean`), which
needs nothing of the steps.
-/

@[expose] public section


namespace Kernel
namespace Creation

/-! ## Extending the history -/

private theorem fold_eq {α β : Type} {f g : α → β → α} (xs : List β)
    (h : ∀ x ∈ xs, ∀ a, f a x = g a x) (a : α) :
    xs.foldl f a = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h x (by simp)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem get_old (t : History) (e : Event) {i : Nat} (hi : i < t.size) :
    (t.push e)[i]? = t[i]? := by
  rw [← Array.getElem?_toList, Array.toList_push, List.getElem?_append_left (by simpa using hi),
    Array.getElem?_toList]

private theorem get_new (t : History) (e : Event) : (t.push e)[t.size]? = some e := by
  simp

theorem last_push (t : History) (e : Event) (r : Root) :
    lastBind (t.push e) r =
      match e.kind with
      | .refBind q ts b => if q == r then some (t.size, ts, b) else lastBind t r
      | _ => lastBind t r := by
  let read := fun (u : History) (acc : Option (Nat × List Place × RefSupport)) (i : Nat) =>
    match (u[i]? : Option Event) with
    | some x =>
      match x.kind with
      | .refBind q ts b => if q == r then some (i, ts, b) else acc
      | _ => acc
    | none => acc
  have he : (List.range t.size).foldl (read (t.push e)) none =
      (List.range t.size).foldl (read t) none := by
    apply fold_eq
    intro i hi acc
    simp only [read, get_old t e (List.mem_range.mp hi)]
  unfold lastBind
  change (List.range (t.push e).size).foldl (read (t.push e)) none = _
  rw [Array.size_push, List.range_succ, List.foldl_append, he, List.foldl_cons, List.foldl_nil]
  simp only [read, get_new]
  cases e with
  | mk s k a _ => cases k <;> rfl

/-- An event that completes no atomic statement completes none a reference was
formed under. -/
theorem completes_none {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (h : ∀ o, e.kind ≠ .atomicEnd o) : completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o kind
    exact absurd kind (h o)
  · rfl

/-- The completion of a statement ends no reference that lies in no object's
state. -/
theorem completes_away {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (h : ∀ q ∈ ts ++ base.places, ∀ o, q.root ≠ .state o) : completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o _
    have none : ((ts ++ base.places).any fun q => q.root == .state o) = false :=
      List.any_eq_false.mpr fun q hq hit => h q hq o (beq_iff_eq.mp hit)
    rw [none, Bool.and_false]
  · rfl

/-- The completion of a statement by another strand ends no reference of this
one. -/
theorem completes_other {r : Root} {ts : List Place} {base : RefSupport} {e : Event}
    (h : ∀ o, e.kind = .atomicEnd o → r.strand? ≠ some e.strand) : completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o kind
    rw [beq_false_of_ne (h o kind), Bool.false_and]
  · rfl

/-- A new event that neither binds nor invalidates the reference, and does not
complete its statement, keeps validity. The index recorded for the binding is
unchanged. -/
theorem valid_push {t : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (hb : lastBind t r = some (i, ts, base)) (hv : refValid t r = true) (e : Event)
    (same : lastBind (t.push e) r = lastBind t r)
    (ok : ∀ ev, invEvOf (fun _ => none) e = some ev →
      ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
        (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false)
    (calm : completesState r ts base e = false := by rfl) :
    refValid (t.push e) r = true := by
  simp only [refValid, refValidWith, same, hb, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at hv ⊢
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk.1) with lt | eq
  · rw [get_old t e lt]
    exact hv k ⟨lt, hk.2⟩
  · subst k
    simp only [get_new, calm, Bool.not_false, Bool.true_and]
    cases h : invEvOf (fun _ => none) e with
    | none => rfl
    | some ev =>
      obtain ⟨h₁, h₂, h₃⟩ := ok ev h
      cases ev <;> simp_all only [Bool.not_false, Bool.and_true]

end Creation

namespace ConsumeKeeps

theorem lastBind_of_valid {t : History} {R : Root} (hv : refValid t R = true) :
    ∃ i ts base, lastBind t R = some (i, ts, base) := by
  unfold refValid refValidWith at hv
  cases hb : lastBind t R with
  | none => simp [hb] at hv
  | some x =>
    obtain ⟨i, ts, base⟩ := x
    exact ⟨i, ts, base, rfl⟩

end ConsumeKeeps

/-- A reference the trace binds last is valid right after its binding. -/
theorem refValid_push_bind (t : History) (e : Event) {r : Root} {ts : List Place} {base : RefSupport}
    (kind : e.kind = .refBind r ts base) : refValid (t.push e) r = true := by
  have hl : lastBind (t.push e) r = some (t.size, ts, base) := by
    rw [Creation.last_push, kind]
    simp
  simp only [refValid, refValidWith, hl, List.all_eq_true, List.mem_filter, List.mem_range,
    Array.size_push]
  intro k hk
  have lt : t.size < k := by simpa using hk.2
  have le : k < t.size + 1 := hk.1
  exfalso
  omega

namespace OtherSteps

variable {t : History} {r : Root} {e : Event}

/-- The event puts no reference into a root. -/
def Unbinding (e : Event) : Prop := ∀ r ts b, e.kind ≠ .refBind r ts b

theorem last_unbinding (quiet : Unbinding e) : lastBind (t.push e) r = lastBind t r := by
  rw [Creation.last_push]
  split
  · rename_i q us b kind
    exact (quiet q us b kind).elim
  · rfl

end OtherSteps

namespace DescribeProof

variable {t : History} {r : Root} {e : Event}

theorem valid_before (same : lastBind (t.push e) r = lastBind t r) (valid : refValid (t.push e) r = true) :
    refValid t r = true := by
  obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  rw [same] at last
  simp only [refValid, refValidWith, same, last, List.all_eq_true, List.mem_filter, List.mem_range,
    Array.size_push] at valid ⊢
  intro k hk
  have old := valid k ⟨Nat.lt_succ_of_lt hk.1, hk.2⟩
  rw [Creation.get_old t e hk.1] at old
  exact old

end DescribeProof
end Kernel
