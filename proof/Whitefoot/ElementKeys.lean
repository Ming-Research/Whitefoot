module

/-!
# The elements a cell stands for, and their keys

The members of an overlap site can accumulate the elements of an array, each
member choosing its elements as it runs [PAR-4]. The site then lists one cell
that stands for a family of elements, and a member's copy of it is one keyed
component with an entry for each element (`Whitefoot/Value.lean`,
`EntryDefault.filled`). This file gives a family's elements, the path to each,
and the number that keys its entry.
-/

@[expose] public section


namespace Kernel

/-- The elements a cell stands for below the place it names: the steps from
that place to an element, `none` being a step to any part, and which elements
the cell takes, told by the parts chosen at those free steps. -/
structure Elements where
  steps : List (Option Nat)
  only : List Nat → Bool := fun _ => true

namespace Elements

/-! ## Two numbers as one -/

/-- The sum of the numbers up to `s`. -/
def triangle : Nat → Nat
  | 0 => 0
  | s + 1 => triangle s + (s + 1)

/-- Two numbers as one, along the diagonals. -/
def pair (a b : Nat) : Nat := triangle (a + b) + b

/-- The pair after a pair along the diagonals. -/
def after : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

/-- The two numbers `pair` made one. -/
def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => after (unpair n)

theorem pair_after (x : Nat × Nat) : pair (after x).1 (after x).2 = pair x.1 x.2 + 1 := by
  obtain ⟨a, b⟩ := x
  cases a with
  | zero => exact congrArg (fun s => triangle s + b + 1) (Nat.zero_add b).symm
  | succ a =>
    have e : a + (b + 1) = a + 1 + b := by omega
    exact congrArg (fun s => triangle s + b + 1) e

theorem pair_unpair : ∀ n, pair (unpair n).1 (unpair n).2 = n
  | 0 => rfl
  | n + 1 => by rw [unpair, pair_after, pair_unpair n]

theorem unpair_of_pair : ∀ (n a b : Nat), pair a b = n → unpair n = (a, b)
  | 0, a, b, h => by
    have zero : b = 0 := by unfold pair at h; omega
    subst zero
    cases a with
    | zero => rfl
    | succ a => simp [pair, triangle] at h
  | n + 1, a, b, h => by
    cases b with
    | zero =>
      cases a with
      | zero => simp [pair, triangle] at h
      | succ a =>
        have step := pair_after (0, a)
        have before : pair 0 a = n := by
          simp only [after] at step
          omega
        exact congrArg after (unpair_of_pair n 0 a before)
    | succ b =>
      have step := pair_after (a + 1, b)
      have before : pair (a + 1) b = n := by
        simp only [after] at step
        omega
      exact congrArg after (unpair_of_pair n (a + 1) b before)

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := unpair_of_pair _ a b rfl

/-! ## The parts chosen at the free steps as one number -/

/-- The key of the element whose free steps chose these parts. One free step
is keyed by the part itself. -/
def code : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: b :: k => pair a (code (b :: k))

/-- The parts chosen at `m` free steps, from the key. -/
def decode : Nat → Nat → List Nat
  | 0, _ => []
  | 1, n => [n]
  | m + 2, n => (unpair n).1 :: decode (m + 1) (unpair n).2

theorem decode_length : ∀ m n, (decode m n).length = m
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, n => by rw [decode, List.length_cons, decode_length (m + 1)]

theorem decode_code : ∀ k : List Nat, decode k.length (code k) = k
  | [] => rfl
  | [_] => rfl
  | a :: b :: k => by
    show decode (k.length + 2) (pair a (code (b :: k))) = _
    rw [decode, unpair_pair]
    exact congrArg (a :: ·) (decode_code (b :: k))

/-! ## The path to an element -/

/-- How many steps are free. -/
def free : List (Option Nat) → Nat
  | [] => 0
  | some _ :: steps => free steps
  | none :: steps => free steps + 1

/-- The path the steps give for the parts chosen at the free ones. -/
def join : List (Option Nat) → List Nat → List Nat
  | [], _ => []
  | some i :: steps, k => i :: join steps k
  | none :: steps, i :: k => i :: join steps k
  | none :: _, [] => []

/-- The parts a path chooses at the free steps, and the rest of the path below
the element, where the path reaches one. -/
def split : List (Option Nat) → List Nat → Option (List Nat × List Nat)
  | [], l => some ([], l)
  | some j :: steps, i :: l => if i = j then split steps l else none
  | none :: steps, i :: l => (split steps l).map fun x => (i :: x.1, x.2)
  | _ :: _, [] => none

theorem split_iff : ∀ (steps : List (Option Nat)) (l : List Nat) (k : List Nat) (r : List Nat),
    split steps l = some (k, r) ↔ k.length = free steps ∧ l = join steps k ++ r
  | [], l, k, r => by
    cases k <;> simp [split, free, join, eq_comm]
  | some j :: steps, [], k, r => by simp [split, join]
  | none :: steps, [], k, r => by
    cases k <;> simp [split, free, join]
  | some j :: steps, i :: l, k, r => by
    by_cases eq : i = j
    · simp [split, free, join, eq, split_iff steps l k r]
    · simp [split, free, join, eq]
  | none :: steps, i :: l, k, r => by
    cases k with
    | nil => simp [split, free]
    | cons a k =>
      simp only [split, Option.map_eq_some_iff, Prod.mk.injEq, List.cons.injEq, Prod.exists, free, join,
        List.length_cons, Nat.add_right_cancel_iff, List.cons_append]
      constructor
      · rintro ⟨k', r', h, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨len, eq⟩ := (split_iff steps l _ _).mp h
        exact ⟨len, rfl, eq⟩
      · rintro ⟨len, rfl, eq⟩
        exact ⟨k, r, (split_iff steps l k r).mpr ⟨len, eq⟩, ⟨rfl, rfl⟩, rfl⟩

/-! ## A family's elements by key -/

/-- The path to the element with key `n`. -/
def path (e : Elements) (n : Nat) : List Nat := join e.steps (decode (free e.steps) n)

/-- Whether `n` is the key of an element the cell takes. -/
def takes (e : Elements) (n : Nat) : Bool :=
  decide (code (decode (free e.steps) n) = n) && e.only (decode (free e.steps) n)

/-- The key of the element a path reaches and the rest of the path below it,
where the cell takes that element. -/
def slot (e : Elements) (l : List Nat) : Option (Nat × List Nat) :=
  match split e.steps l with
  | some (k, r) => if e.only k then some (code k, r) else none
  | none => none

theorem slot_iff (e : Elements) (l : List Nat) (n : Nat) (r : List Nat) :
    e.slot l = some (n, r) ↔ e.takes n = true ∧ l = e.path n ++ r := by
  unfold slot takes path
  constructor
  · intro h
    split at h
    · rename_i k r' eq
      split at h
      · rename_i only
        cases h
        obtain ⟨len, rfl⟩ := (split_iff _ _ _ _).mp eq
        rw [← len, decode_code]
        simp [only]
      · cases h
    · cases h
  · rintro ⟨h, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [(split_iff _ _ _ _).mpr ⟨decode_length _ _, rfl⟩]
    simp [h.1, h.2]

/-- One path reaches one element. -/
theorem path_unique {e : Elements} {n n' : Nat} {r r' : List Nat} (h : e.takes n = true) (h' : e.takes n' = true)
    (eq : e.path n ++ r = e.path n' ++ r') : n = n' ∧ r = r' := by
  have a := (e.slot_iff _ n r).mpr ⟨h, rfl⟩
  have b := (e.slot_iff _ n' r').mpr ⟨h', rfl⟩
  rw [eq, b] at a
  cases a
  exact ⟨rfl, rfl⟩

end Elements

end Kernel
