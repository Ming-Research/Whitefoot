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

theorem inv_none {e : Event} (h : invEvOf (fun _ => none) e = none)
    (binding : Option (Root × List Place × RefSupport)) :
    invEvOf (fun _ => none) e binding = none := by
  cases k : e.kind with
  | access a => cases ak : a.kind <;> simp [invEvOf, k, ak] at h ⊢
  | _ => simp [invEvOf, k] at h ⊢

/-- A new event that neither binds nor invalidates the reference, and does not
complete its statement, keeps validity. The index recorded for the binding is
unchanged. -/
theorem valid_push {t : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (hb : lastBind t r = some (i, ts, base)) (hv : refValid t r = true) (e : Event)
    (same : lastBind (t.push e) r = lastBind t r)
    (ok : ∀ ev, invEvOf (fun _ => none) e (some (r, ts, base)) = some ev →
      ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
        (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false)
    (calm : completesState r ts base e = false := by rfl) :
    refValid (t.push e) r = true := by
  simp only [refValid, refValidWith, survivesWith, same, hb, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at hv ⊢
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk.1) with lt | eq
  · rw [get_old t e lt]
    exact hv k ⟨lt, hk.2⟩
  · subst k
    simp only [get_new, calm, Bool.not_false, Bool.true_and]
    cases h : invEvOf (fun _ => none) e (some (r, ts, base)) with
    | none => rfl
    | some ev =>
      obtain ⟨h₁, h₂, h₃⟩ := ok ev h
      cases ev <;> simp_all only [Bool.not_false, Bool.and_true]

end Creation

namespace Joins

theorem fold_inv {α β : Type} {xs : List α} {f : β → α → β} (I : β → Prop) {init : β}
    (hi : I init) (step : ∀ y, I y → ∀ x ∈ xs, I (f y x)) : I (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (step init hi x (by simp)) (fun y hy z hz => step y hy z (by simp [hz]))

end Joins

namespace ConsumeKeeps

theorem append_cons_toArray (t : History) (e : Event) (es : List Event) :
    t ++ (e :: es).toArray = (t.push e) ++ es.toArray := by
  apply Array.ext'
  simp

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

variable {t : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport} {e : Event}

/-- The event puts no reference into a root. -/
def Unbinding (e : Event) : Prop := ∀ r ts b, e.kind ≠ .refBind r ts b

/-- The event does not end a reference of root `r` to the places `ts`. -/
def Spares (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Prop :=
  ∀ ev, invEvOf (fun _ => none) e (some (r, ts, base)) = some ev →
    ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
      (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false

theorem last_unbinding (quiet : Unbinding e) : lastBind (t.push e) r = lastBind t r := by
  rw [Creation.last_push]
  split
  · rename_i q us b kind
    exact (quiet q us b kind).elim
  · rfl

/-- The last binding of a root is an event of the trace. -/
theorem last_below (last : lastBind t r = some (i, ts, base)) : i < t.size := by
  have all : ∀ z, lastBind t r = some z → z.1 < t.size := by
    unfold lastBind
    refine Joins.fold_inv
      (I := fun acc : Option (Nat × List Place × RefSupport) => ∀ z, acc = some z → z.1 < t.size)
      (fun _ h => by cases h) ?_
    intro acc old k hk z hz
    have lt := List.mem_range.mp hk
    try dsimp only at hz
    split at hz
    · split at hz
      · split at hz
        · cases hz
          exact lt
        · exact old z hz
      · exact old z hz
    · exact old z hz
  exact all _ last

/-- Appending an event that leaves the last binding unchanged can only
end it. This equation also handles a binding at a different root. -/
theorem valid_push_same {t : History} {e : Event} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (last : lastBind t r = some (i, ts, base)) (same : lastBind (t.push e) r = lastBind t r) :
    refValid (t.push e) r = (refValid t r && survivesWith (fun _ => none) r ts base e) := by
  have lt : i < t.size := last_below last
  have there : (t.push e)[t.size]? = some e := by simp
  simp only [refValid, refValidWith, same, last, Array.size_push, List.range_succ, List.filter_append,
    List.all_append]
  congr 1
  · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun k => ?_
    refine imp_congr_right fun hk => ?_
    rw [Creation.get_old t e (List.mem_range.mp (List.mem_filter.mp hk).1)]
  · simp only [List.filter_cons, lt, decide_true, ite_true, List.filter_nil, List.all_cons, List.all_nil,
      Bool.and_true, there]

theorem valid_of_push (last : lastBind t r = some (i, ts, base)) (quiet : Unbinding e)
    (valid : refValid (t.push e) r = true) :
    refValid t r = true ∧ Spares r ts base e ∧ completesState r ts base e = false := by
  simp only [refValid, refValidWith, survivesWith, last_unbinding quiet, last, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at valid ⊢
  refine ⟨fun k hk => ?_, ?_⟩
  · have old := valid k ⟨Nat.lt_succ_of_lt hk.1, hk.2⟩
    rw [Creation.get_old t e hk.1] at old
    exact old
  · have new := valid t.size ⟨Nat.lt_succ_self _, decide_eq_true (last_below last)⟩
    have there : (t.push e)[t.size]? = some e := by simp
    rw [there] at new
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at new
    obtain ⟨calm, new⟩ := new
    refine ⟨fun ev hev => ?_, calm⟩
    simp only [hev, Bool.and_eq_true, Bool.not_eq_true'] at new
    refine ⟨new.1.1, new.1.2, ?_⟩
    cases ev <;> exact new.2

end OtherSteps

namespace DescribeProof

open OtherSteps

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

/-- A reference put into one root leaves those of the others as they were. -/
theorem valid_after_bind {q : Root} {ts : List Place} {b : RefSupport} (kind : e.kind = .refBind q ts b)
    (other : q ≠ r) : refValid (t.push e) r = refValid t r := by
  have same : lastBind (t.push e) r = lastBind t r := by
    rw [Creation.last_push, kind]
    simp [other]
  have none_ : invEvOf (fun _ => none) e = none := by
    simp [invEvOf, kind]
  rw [Bool.eq_iff_iff]
  constructor
  · exact valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    refine Creation.valid_push last valid e same (fun ev h => ?_)
      (Creation.completes_none fun o ends => by simp [kind] at ends)
    rw [Creation.inv_none none_] at h
    cases h

end DescribeProof
end Kernel
