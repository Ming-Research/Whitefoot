import Whitefoot.TypeProof.Expansion
import Whitefoot.TypeProof.Subst

/-! # Type and const columns of expanded arguments -/

namespace Kernel.L3

theorem argument_counts (xs : List Argument) :
    (typeParts xs).length = (xs.map Argument.kind).count .ty ∧
    (constants xs).length = (xs.map Argument.kind).count .const := by
  unfold constants
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases x <;> simp only [typeParts, typePart, Option.toList, List.singleton_append,
      List.nil_append, List.map_cons, Argument.kind, List.count_cons, List.filterMap_cons,
      List.length_cons, ih.1, ih.2] <;> exact ⟨rfl, rfl⟩

private theorem const_scoped {c : CArg} (h : c.closed = true) : ConstScoped 0 c := by
  induction c with
  | lit | named => trivial
  | param => cases h
  | op _ _ _ left right =>
    rw [CArg.closed, Bool.and_eq_true] at h
    exact ⟨left h.1, right h.2⟩

theorem constants_scoped {xs : List Argument} (h : closedArgs xs = true) :
    ∀ c ∈ constants xs, ConstScoped 0 c := by
  induction xs with
  | nil => intro c hc; cases hc
  | cons a xs ih =>
    rw [closedArgs, Bool.and_eq_true] at h
    intro c hc
    unfold constants at hc
    rw [List.filterMap_cons] at hc
    cases a with
    | constant d =>
      rcases List.mem_cons.mp hc with rfl | mem
      · exact const_scoped h.1
      · exact ih h.2 _ mem
    | _ => exact ih h.2 _ hc

mutual
private theorem part_scoped (a : Argument) (h : a.closed = true) :
    ∀ t ∈ (typePart a).toList, Scoped 0 0 t := by
  cases a with
  | typeParam | fnParam => cases h
  | constant | function => intro t ht; cases ht
  | int | float | unit => simp [typePart, Scoped, Ty.paramsIn, Ty.withArgs]
  | nominal d xs =>
    intro t ht
    change t ∈ [Ty.named d (typeParts xs) (constants xs)] at ht
    obtain rfl := List.mem_singleton.mp ht
    exact scoped_named.mpr ⟨types_scoped xs h, constants_scoped (xs := xs) h⟩

theorem types_scoped (xs : List Argument) (h : closedArgs xs = true) :
    ∀ t ∈ typeParts xs, Scoped 0 0 t := by
  cases xs with
  | nil => intro t ht; cases ht
  | cons a xs =>
    rw [closedArgs, Bool.and_eq_true] at h
    intro t ht
    rw [typeParts, List.mem_append] at ht
    exact ht.elim (part_scoped a h.1 t) (types_scoped xs h.2 t)
end

/-! ## Erasure preserves both columns -/

theorem constantsErase (inside : Bool) (xs : List Argument) : constants (eraseArgs inside xs) = constants xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold constants at *
    cases a <;> cases inside <;> simp [eraseArgs, Argument.kind, Argument.erase, ih]

mutual
theorem typeErase (a : Argument) : typePart a.erase = typePart a := by
  cases a with
  | nominal id xs => simp only [Argument.erase, typePart, typesErase true xs, constantsErase]
  | _ => rfl

theorem typesErase (inside : Bool) (xs : List Argument) : typeParts (eraseArgs inside xs) = typeParts xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [eraseArgs]
    split
    · rename_i test
      have fn : a.kind = .fn := beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).2
      have empty : typePart a = none := by cases a <;> first | rfl | contradiction
      rw [typeParts, empty, typesErase inside xs]
      rfl
    · rw [typeParts, typeErase a, typesErase inside xs, typeParts]
end

theorem nominal_columns (xs : List Argument) :
    (eraseArgs true xs).length = (typeParts xs).length + (constants xs).length ∧
    encodeFns (eraseArgs true xs) = [] ∧ keptTypeParts (eraseArgs true xs) = typeParts xs := by
  induction xs with
  | nil => exact ⟨rfl, by simp [eraseArgs, encodeFns], rfl⟩
  | cons a xs ih =>
    obtain ⟨len, fns, ts⟩ := ih
    unfold constants at len ⊢
    cases a <;> simp [eraseArgs, Argument.erase, Argument.kind, encodeFns, keptTypeParts,
      keptTypePart, typeParts, typePart, typesErase, constantsErase, len, fns, ts,
      Nat.succ_add, Nat.add_assoc]

private theorem retained_kinds (xs : List Argument) :
    (eraseArgs true xs).map Argument.kind = (xs.map Argument.kind).filter (· != .fn) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [eraseArgs, Argument.kind, Argument.erase, ih]

/-- With a common nominal header the only choice of arity is the final
capacity. Its presence changes the length even after erasure. -/
theorem nominal_kinds {xs ys : List Argument} {sc : NameScope} {d : DeclId}
    (x : fitsNominal sc d xs = true) (y : fitsNominal sc d ys = true)
    (len : (eraseArgs true xs).length = (eraseArgs true ys).length) :
    xs.map Argument.kind = ys.map Argument.kind := by
  have widths : ((xs.map Argument.kind).filter (· != .fn)).length =
      ((ys.map Argument.kind).filter (· != .fn)).length := by
    rw [← retained_kinds, ← retained_kinds, List.length_map, List.length_map, len]
  cases h : nominalHeader sc d with
  | none => simp [fitsNominal, h] at x
  | some ks =>
    simp only [fitsNominal, h, Option.any_some, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at x y
    rcases x with a | ⟨a, _⟩ <;> rcases y with b | ⟨b, _⟩
    · exact a.trans b.symm
    · rw [a.trans b.symm] at widths
      simp at widths
    · rw [b.trans a.symm] at widths
      simp at widths
    · exact List.append_cancel_right (a.trans b.symm)

theorem splitParts {α : Type} {l r u v : List α}
    (eq : l ++ r = u ++ v) (len : l.length = u.length) : l = u ∧ r = v := by
  have first := congrArg (List.take l.length) eq
  simp only [List.take_left] at first
  rw [len, List.take_left] at first
  subst u
  exact ⟨rfl, List.append_cancel_left eq⟩

end Kernel.L3
