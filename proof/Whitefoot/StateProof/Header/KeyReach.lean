module

public import Whitefoot.StateProof.Header.Names
public import Whitefoot.StateProof.Beside

/-! # Physical reach and stored cells [STATE-5]

A map has a slot even at an index omitted from its sparse representation.
A write below a map payload, in contrast, needs a present payload.
-/

@[expose] public section

namespace Kernel.StateProof

open HeaderPlaces

variable {o w : Owned} {p : Path} {y : Option Owned}

theorem ReachesWithKeys.above {q : Path} (h : ReachesWithKeys o p) (pre : q <+: p) :
    ReachesWithKeys o q := fun x i hx => h x i (hx.trans pre)

theorem ReachesWithKeys.unmapped (h : ReachesWithKeys o p) (plain : o.unmapped p = true) : Reaches o p := by
  rintro q i ⟨r, eq⟩
  refine (h q i ⟨r, eq⟩).resolve_right ?_
  rintro ⟨m, hm⟩
  rw [List.append_assoc, List.singleton_append] at eq
  exact unmapped_iff.1 plain q _ eq.symm (List.cons_ne_nil _ _) m hm

/-- The exact extra condition needed by finite enumeration. -/
theorem ReachesWithKeys.listed (h : ReachesWithKeys o p) :
    ListedIn (some o) p ↔ ∀ q i, q ++ [i] <+: p → ∀ s, o.at? q = some (.keyed s) → i ∈ s.keys := by
  constructor
  · intro all q i pre s at_
    obtain ⟨u, hu, mem⟩ := all q i pre
    obtain rfl := Option.some.inj (at_.symm.trans hu)
    exact mem
  · intro stored q i pre
    rcases h q i pre with ⟨hp, t, ps, at_, lt⟩ | ⟨s, at_⟩
    · exact ⟨_, at_, List.mem_range.mpr lt⟩
    · exact ⟨_, at_, stored q i pre s at_⟩

/-- A successful write strictly below a map slot proves that the old
map already stored this key. No such conclusion holds at the slot. -/
theorem setAt_below_map {q r : Path} {i j : Nat} {s : Sparse}
    (put : o.setAt (q ++ i :: j :: r) y = some w)
    (at_ : o.at? q = some (.keyed s)) (layout : s.numbers = .map false) : i ∈ s.keys := by
  apply Sparse.mem_keys.mpr
  intro absent
  have read := Sparse.get_unstored absent
  rw [layout] at read
  obtain ⟨a, b, ha, _, set⟩ := setAt_above q i (j :: r) o w y put
  obtain rfl := Option.some.inj (at_.symm.trans ha)
  cases r with
  | nil => simp [Owned.setAt, read, Sparse.absent, Parts.set?] at set
  | cons => simp [Owned.setAt, read, Sparse.absent, Parts.get?] at set

/-- No path below a default leads to a nested table. -/
private theorem absent_not_table (d : EntryDefault) (i : Nat) (q : Path) (s : Sparse) :
    (Sparse.absent d i).at? q ≠ some (.keyed s) := by
  cases q with
  | nil => cases d with
    | map b => cases b <;> simp [Sparse.absent, Owned.at?]
    | filled => simp [Sparse.absent, Owned.at?]
  | cons j q =>
    cases d with
    | map b => cases b <;> simp [Sparse.absent, Owned.at?, Parts.get?]
    | filled f =>
      cases j <;> cases f <;> cases q <;>
        simp [Sparse.absent, EntryFill.parts, Owned.at?, Parts.get?]

/-- The finite walk finds a stored key at any depth, even if the cell
itself has no contents. -/
theorem stored_key_below {s : Sparse} {k : Nat} (key : k ∈ s.keys) :
    ∀ (q : Path) {n : Nat} {x : Owned}, Enough n x → x.at? q = some (.keyed s) →
      k ∈ x.storedKeys (n + 1)
  | [], n, x, _, found => by
    obtain rfl : x = .keyed s := Option.some.inj found
    rw [Owned.storedKeys]
    exact List.mem_append_left _ key
  | i :: q, n, x, enough, found => by
    rw [at_cons] at found
    obtain ⟨child, at_, below⟩ := Option.bind_eq_some_iff.mp found
    have mem : i ∈ x.partNumbers := by
      cases x with
      | agg hp t ps =>
        rw [at_part] at at_
        refine List.mem_range.mpr ?_
        cases get : ps.get? i with
        | none => rw [get] at at_; cases at_
        | some c => exact get?_lt ps i c get
      | keyed m =>
        rw [at_keyed] at at_
        apply Sparse.mem_keys.mpr
        intro missing
        rw [Sparse.get_unstored missing] at at_
        cases at_
        exact absent_not_table _ _ _ _ below
      | _ => simp [Owned.at?] at at_
    obtain ⟨m, rfl, smaller⟩ := Enough.step at_ enough
    rw [Owned.storedKeys]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, mem, ?_⟩)
    rw [at_]
    exact stored_key_below key q smaller below

/-- If a compatible key is missing from both traversals, both reads
use the same default. The entire suffix agrees in that case. -/
theorem listed_or_equal {h : Owned} (reach : ReachesWithKeys o p)
    (layout : ∀ q i, q ++ [i] <+: p → ∀ s, o.at? q = some (.keyed s) →
      ∃ t, h.at? q = some (.keyed t) ∧ s.numbers = t.numbers) :
    ListedIn (some o) p (h.storedKeys (h.size + 1)) ∨ o.at? p = h.at? p := by
  by_cases eq : o.at? p = h.at? p
  · exact .inr eq
  left
  intro q i pre
  rcases reach q i pre with ⟨hp, tag, ps, at_, lt⟩ | ⟨s, at_⟩
  · refine ⟨_, at_, ?_⟩
    cases h.storedKeys (h.size + 1) <;> exact List.mem_range.mpr lt
  obtain ⟨t, ht, same⟩ := layout q i pre s at_
  refine ⟨_, at_, ?_⟩
  have mem : i ∈ s.keys ∨ i ∈ h.storedKeys (h.size + 1) := by
    by_cases a : s.find? i = none
    · by_cases b : t.find? i = none
      · exfalso
        apply eq
        refine at_below (p := q ++ [i]) ?_ pre
        rw [rel_at?_append, rel_at?_append, at_, ht, Option.bind_some, Option.bind_some,
          at_keyed, at_keyed, Sparse.get_unstored a, Sparse.get_unstored b, same]
      exact .inr (stored_key_below (Sparse.mem_keys.mpr b) q (.inl (Nat.le_refl _)) ht)
    exact .inl (Sparse.mem_keys.mpr a)
  cases keys : h.storedKeys (h.size + 1) with
  | nil =>
    rw [keys] at mem
    exact mem.resolve_right List.not_mem_nil
  | cons k ks =>
    rw [keys] at mem
    exact List.mem_append.mpr mem

end Kernel.StateProof
