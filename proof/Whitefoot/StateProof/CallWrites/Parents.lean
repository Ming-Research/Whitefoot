module

public import Whitefoot.StateProof.Header.Places

/-! # Equality below a returned write, including sparse parents -/

@[expose] public section

namespace Kernel.StateProof.CallWrites

theorem writeShapeAt_nil (a : Option Owned) : writeShapeAt a [] = a.map Owned.writeShape := by
  unfold writeShapeAt
  rw [Writes.bind_at_nil]

theorem admits_parent {w : Owned} {x : Path} (h : (writeShapeAt (some w) x).join.isSome = true) (z : Int) :
    lengthAdmits (w.at? x) z = false := by
  rw [writeShapeAt_some] at h
  cases hx : w.at? x with
  | none => rfl
  | some v =>
    rw [hx] at h
    cases v <;> first | rfl | cases h

private theorem matching {a b : Owned} (eq : a.writeShape = b.writeShape) (ok : a.writeShape.isSome = true) :
    SameParts a b ∧ a.heap? = b.heap? := by
  cases a
  case agg hp t ps =>
    cases b
    case agg =>
      simp only [Owned.writeShape, Option.some.injEq, WriteShape.agg.injEq] at eq
      obtain ⟨rfl, rfl, length⟩ := eq
      exact ⟨.agg _ _ _ _ _ length, rfl⟩
    all_goals cases eq
  case keyed =>
    cases b
    case keyed =>
      simp only [Owned.writeShape, Option.some.injEq, WriteShape.keyed.injEq] at eq
      exact ⟨.keyed _ _ eq, rfl⟩
    all_goals cases eq
  all_goals cases ok

/-- Parent layouts retain the tag of an aggregate and distinguish a
sparse table from all scalar values. -/
theorem parent_variant {a b : Owned} (eq : a.writeShape = b.writeShape) (ok : b.writeShape.isSome = true) :
    SameVariant a b := by
  cases (matching eq (by rw [eq]; exact ok)).1 with
  | agg => exact .inl ⟨_, rfl, rfl⟩
  | keyed => exact .inr ⟨_, _, rfl, rfl⟩

theorem keyed_parent {a b : Owned} {x : Path} {s : Sparse}
    (eq : writeShapeAt (some a) x = writeShapeAt (some b) x) (hit : a.at? x = some (.keyed s)) :
    ∃ t, b.at? x = some (.keyed t) := by
  rw [writeShapeAt_some, writeShapeAt_some, hit, Option.map_some] at eq
  obtain ⟨v, found, same⟩ := Option.map_eq_some_iff.mp eq.symm
  cases v
  case keyed => exact ⟨_, found⟩
  all_goals cases same

/-- An absent key may yield a default entry. The depth bound covers
these entries as well as the children stored explicitly. -/
private theorem write_value_ext (n : Nat) (a b : Owned) (bound : HeaderPlaces.Enough n a)
    (h : ∀ x : Path, a.at? x = b.at? x ∨
      (writeShapeAt (some a) x = writeShapeAt (some b) x ∧ (writeShapeAt (some a) x).join.isSome = true)) :
    a = b := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    rcases h [] with same | ⟨eq, ok⟩
    · exact Option.some.inj same
    rw [writeShapeAt_nil, writeShapeAt_nil, Option.map_some, Option.map_some, Option.some.injEq] at eq
    rw [writeShapeAt_nil] at ok
    obtain ⟨parts, heap⟩ := matching eq ok
    refine parts.ext heap fun i => ?_
    rcases h [i] with same | ⟨layout, present⟩
    · exact same
    rw [writeShapeAt_some, writeShapeAt_some] at layout
    rw [writeShapeAt_some] at present
    cases ha : a.at? [i] with
    | none => rw [ha] at present; cases present
    | some u =>
      rw [ha, Option.map_some] at layout
      obtain ⟨v, hb, _⟩ := Option.map_eq_some_iff.mp layout.symm
      rw [hb]
      obtain ⟨m, size, smaller⟩ := HeaderPlaces.Enough.step ha bound
      refine congrArg some (ih m (by omega) u v smaller fun x => ?_)
      simpa only [writeShapeAt_some, rel_at?_append, ha, hb, Option.bind_some] using h ([i] ++ x)

theorem write_content_ext {A B : Option Owned}
    (h : ∀ x : Path, (A.bind fun w => w.at? x) = (B.bind fun w => w.at? x) ∨
      (writeShapeAt A x = writeShapeAt B x ∧ (writeShapeAt A x).join.isSome = true)) : A = B := by
  cases A <;> cases B
  case some.some a b => exact congrArg some (write_value_ext a.size a b (.inl (Nat.le_refl _)) h)
  all_goals first | rfl | simpa [Owned.at?, writeShapeAt_nil] using h []

end Kernel.StateProof.CallWrites
