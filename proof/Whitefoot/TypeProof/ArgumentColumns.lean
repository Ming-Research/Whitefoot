module

public import Whitefoot.TypeProof.Expansion
public import Whitefoot.TypeProof.Subst

/-! # Type and const columns of expanded arguments -/

@[expose] public section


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

theorem function_count (xs : List Argument) :
    (fnParts xs).length = (xs.map Argument.kind).count .fn := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [fnParts, fnPart, Argument.kind, ih]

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
theorem function_scoped (a : Argument) (h : a.closed = true) :
    ∀ g ∈ (fnPart a).toList, ScopedFn 0 0 g := by
  cases a with
  | function r xs =>
    intro g hg
    change g ∈ [FnTy.fn r (typeParts xs) (constants xs) (fnParts xs)] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact scoped_fn.mpr ⟨types_scoped xs h, constants_scoped (xs := xs) h, functions_scoped xs h⟩
  | typeParam | fnParam => cases h
  | _ => intro g hg; cases hg

theorem functions_scoped (xs : List Argument) (h : closedArgs xs = true) :
    ∀ g ∈ fnParts xs, ScopedFn 0 0 g := by
  cases xs with
  | nil => intro g hg; cases hg
  | cons a xs =>
    rw [closedArgs, Bool.and_eq_true] at h
    intro g hg
    rw [fnParts, List.mem_append] at hg
    exact hg.elim (function_scoped a h.1 g) (functions_scoped xs h.2 g)

private theorem part_scoped (a : Argument) (h : a.closed = true) :
    ∀ t ∈ (typePart a).toList, Scoped 0 0 t := by
  cases a with
  | typeParam | fnParam => cases h
  | constant | function => intro t ht; cases ht
  | int | float | unit => simp [typePart, Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]
  | nominal d xs =>
    intro t ht
    change t ∈ [Ty.named d (typeParts xs) (constants xs) (fnParts xs)] at ht
    obtain rfl := List.mem_singleton.mp ht
    exact scoped_named.mpr ⟨types_scoped xs h, constants_scoped (xs := xs) h, functions_scoped xs h⟩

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

theorem key_mem {xs : List Argument} {t : Ty} (h : t ∈ typeParts xs) : t ∈ keyTypes xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [typeParts, List.mem_append] at h
    rw [keyTypes, List.mem_append]
    rcases h with ha | hx
    · left
      cases a <;> first | exact ha | cases ha
    · exact .inr (ih hx)

mutual
/-- `Applied` for the types a key holds covers the function arguments. -/
private theorem function_applied {inv : Inventory} (a : Argument) (h : ∀ t ∈ keyType a, Applied inv t) :
    ∀ g ∈ (fnPart a).toList, AppliedFn inv g := by
  cases a with
  | function r xs =>
    intro g hg
    change g ∈ [FnTy.fn r (typeParts xs) (constants xs) (fnParts xs)] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact applied_fn.mpr ⟨fun t ht => h t (key_mem ht), functions_applied xs h⟩
  | fnParam =>
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    trivial
  | _ => intro g hg; cases hg

theorem functions_applied {inv : Inventory} (xs : List Argument) (h : ∀ t ∈ keyTypes xs, Applied inv t) :
    ∀ g ∈ fnParts xs, AppliedFn inv g := by
  cases xs with
  | nil => intro g hg; cases hg
  | cons a xs =>
    intro g hg
    rw [keyTypes] at h
    rw [fnParts, List.mem_append] at hg
    exact hg.elim (function_applied a (fun t ht => h t (List.mem_append_left _ ht)) g)
      (functions_applied xs (fun t ht => h t (List.mem_append_right _ ht)) g)
end

/-- Every argument is in exactly one of the three columns. -/
theorem argument_columns (xs : List Argument) :
    xs.length = (typeParts xs).length + (constants xs).length + (fnParts xs).length := by
  unfold constants
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [typeParts, typePart, fnParts, fnPart, ih] <;> omega

/-- With a common nominal header the only choice of arity is the final
capacity, whose presence changes the length. -/
theorem nominal_kinds {xs ys : List Argument} {sc : NameScope} {d : DeclId}
    (x : fitsNominal sc d xs = true) (y : fitsNominal sc d ys = true)
    (len : xs.length = ys.length) : xs.map Argument.kind = ys.map Argument.kind := by
  have widths : (xs.map Argument.kind).length = (ys.map Argument.kind).length := by
    rw [List.length_map, List.length_map, len]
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
