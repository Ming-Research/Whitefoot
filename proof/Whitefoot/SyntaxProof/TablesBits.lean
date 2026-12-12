/-!
# Bits, arrays and lists the proof of the grammar's tables reads

General lemmas `TablesModel.lean` and `TablesPacked.lean` share: the bits of
a number below a power of two, of a fold of `|||`, and an array's `getD`
after `ofFn`, `replicate`, `modify` and `set!`.
-/

namespace Kernel.TablesProof

/-- A number below `2 ^ n` has no bit at `n` or above. -/
theorem testBit_eq_false_of_lt {x n k : Nat} (h : x < 2 ^ n) (hk : n ≤ k) : x.testBit k = false := by
  cases hb : x.testBit k
  · rfl
  · exfalso
    have h1 := Nat.ge_two_pow_of_testBit hb
    have h2 : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega

/-- A set bit of a number below `2 ^ n` lies below `n`. -/
theorem lt_of_testBit_of_lt {x n k : Nat} (h : x < 2 ^ n) (hb : x.testBit k = true) : k < n := by
  apply Nat.lt_of_not_le
  intro hk
  rw [testBit_eq_false_of_lt h hk] at hb
  cases hb

/-- A number whose set bits all lie below `n` is below `2 ^ n`. -/
theorem lt_of_bits {x n : Nat} (h : ∀ k, x.testBit k = true → k < n) : x < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit x
  intro k hk
  cases hb : x.testBit k
  · rfl
  · exact absurd (h k hb) (Nat.not_lt_of_le hk)

/-- A bit of a number whose set bits lie below `n`, at `n` or above. -/
theorem testBit_false_of_bits {x n k : Nat} (h : ∀ k, x.testBit k = true → k < n) (hk : ¬ k < n) :
    x.testBit k = false := by
  cases hb : x.testBit k
  · rfl
  · exact absurd (h k hb) hk

/-- A number with a set bit is not zero. -/
theorem ne_zero_of_testBit {x k : Nat} (h : x.testBit k = true) : x ≠ 0 := by
  intro hx
  rw [hx, Nat.zero_testBit] at h
  cases h

/-- A number is not zero exactly when it has a set bit. -/
theorem ne_zero_iff_testBit {x : Nat} : x ≠ 0 ↔ ∃ k, x.testBit k = true :=
  ⟨fun h => Nat.exists_testBit_of_ne_zero h, fun ⟨_, hk⟩ => ne_zero_of_testBit hk⟩

/-- The bits of `if c then a else 0`. -/
theorem testBit_ite_zero (c : Prop) [Decidable c] (a j : Nat) :
    (if c then a else 0).testBit j = (decide c && a.testBit j) := by
  by_cases h : c <;> simp [h]

/-- The bits of `1`. -/
theorem testBit_one' (m : Nat) : (1 : Nat).testBit m = decide (m = 0) := by
  cases m with
  | zero => rfl
  | succ m => rw [Nat.testBit_add_one]; simp

/-- The bits of a fold of `|||`. -/
theorem testBit_foldl_or {α : Type} (l : List α) (f : α → Nat) (m k : Nat) :
    (l.foldl (fun acc x => acc ||| f x) m).testBit k = true ↔
      m.testBit k = true ∨ ∃ x ∈ l, (f x).testBit k = true := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or]
    simp [or_assoc, List.exists_mem_cons]

/-- The bits of a fold that ors `f x` in where `c x` holds. -/
theorem testBit_foldl_ifor {α : Type} (l : List α) (c : α → Bool) (f : α → Nat) (m k : Nat) :
    (l.foldl (fun acc x => if c x = true then acc ||| f x else acc) m).testBit k = true ↔
      m.testBit k = true ∨ ∃ x ∈ l, c x = true ∧ (f x).testBit k = true := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hc : c x = true
    · rw [ite_eq_left hc, Nat.testBit_or]
      simp [hc, or_assoc, List.exists_mem_cons]
    · rw [ite_eq_right hc]
      simp [hc, List.exists_mem_cons]

/-- Two booleans that imply each other are equal. -/
theorem bool_eq_of {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h2 rfl
  · exact (h1 rfl).symm
  · rfl

/-! ## Arrays -/

/-- `getD` below an array's size. -/
theorem getD_of_lt {α : Type} (xs : Array α) {i : Nat} (h : i < xs.size) (d : α) : xs.getD i d = xs[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

/-- `getD` at or past an array's size. -/
theorem getD_of_ge {α : Type} (xs : Array α) {i : Nat} (h : xs.size ≤ i) (d : α) : xs.getD i d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

/-- `getD` of `Array.ofFn`. -/
theorem getD_ofFn {n : Nat} (f : Fin n → Nat) (i : Nat) :
    (Array.ofFn f).getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  by_cases h : i < n
  · rw [getD_of_lt (i := i) (Array.ofFn f) (by simp [h]) 0, dite_eq_left h, Array.getElem_ofFn]
  · rw [getD_of_ge (i := i) (Array.ofFn f) (by simp; omega) 0, dite_eq_right h]

/-- `getD` of `Array.replicate`. -/
theorem getD_replicate {α : Type} (n i : Nat) (v d : α) :
    (Array.replicate n v).getD i d = if i < n then v else d := by
  by_cases h : i < n
  · rw [getD_of_lt (i := i) (Array.replicate n v) (by simp [h]) d, ite_eq_left h, Array.getElem_replicate]
  · rw [getD_of_ge (i := i) (Array.replicate n v) (by simp; omega) d, ite_eq_right h]

/-- `getD` after `modify`. -/
theorem getD_modify {α : Type} (xs : Array α) (a i : Nat) (f : α → α) (d : α) :
    (xs.modify a f).getD i d = if a = i ∧ i < xs.size then f (xs.getD i d) else xs.getD i d := by
  by_cases h : i < xs.size
  · rw [getD_of_lt (i := i) (xs.modify a f) (by simp [h]) d, getD_of_lt xs h d, Array.getElem_modify]
    by_cases ha : a = i
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, h⟩]
    · rw [ite_eq_right ha, ite_eq_right (fun hc => ha hc.1)]
  · rw [getD_of_ge (i := i) (xs.modify a f) (by simp; omega) d, getD_of_ge (i := i) xs (by omega) d,
    ite_eq_right (fun hc => h hc.2)]

/-- `getD` after `set!`. -/
theorem getD_set! {α : Type} (xs : Array α) (a i : Nat) (v d : α) :
    (xs.set! a v).getD i d = if a = i ∧ i < xs.size then v else xs.getD i d := by
  have hs : (xs.set! a v).size = xs.size := by simp
  by_cases h : i < xs.size
  · rw [getD_of_lt (i := i) (xs.set! a v) (by rw [hs]; exact h) d, getD_of_lt xs h d]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds h]
    by_cases ha : a = i
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, h⟩]
    · rw [ite_eq_right ha, ite_eq_right (fun hc => ha hc.1)]
  · rw [getD_of_ge (i := i) (xs.set! a v) (by rw [hs]; omega) d, getD_of_ge (i := i) xs (by omega) d,
    ite_eq_right (fun hc => h hc.2)]

/-- `getD` of an array made from a list. -/
theorem getD_toArray {α : Type} (l : List α) (i : Nat) (d : α) : l.toArray.getD i d = l.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- `getD` of an array as `getD` of its list. -/
theorem getD_toList {α : Type} (xs : Array α) (i : Nat) (d : α) : xs.getD i d = xs.toList.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

end Kernel.TablesProof
