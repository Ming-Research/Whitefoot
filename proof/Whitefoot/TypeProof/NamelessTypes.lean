module

public import Whitefoot.TypeProof.PartTypes

/-! # Types in which no constant keeps its name

`Ty.holdsName` looks through type and function arguments. Substitution adds
no name to them, and a type read from an argument has only the constants that
argument holds. -/

@[expose] public section

namespace Kernel.L3.Nameless

theorem types_any (ts : List Ty) : Ty.holdsNameList ts = ts.any Ty.holdsName := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Ty.holdsNameList, ih]
    rfl

theorem fns_any (fs : List FnTy) : FnTy.holdsNameList fs = fs.any FnTy.holdsName := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [FnTy.holdsNameList, ih]
    rfl

theorem types_iff {ts : List Ty} : Ty.holdsNameList ts = false ↔ ∀ t ∈ ts, t.holdsName = false := by
  rw [types_any]
  simp only [List.any_eq_false, Bool.not_eq_true]

theorem named_iff {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    (Ty.named d ts cs fs).holdsName = false ↔
      (∀ t ∈ ts, t.holdsName = false) ∧ (∀ c ∈ cs, c.holdsName = false) ∧
        ∀ f ∈ fs, f.holdsName = false := by
  rw [Ty.holdsName, types_any, fns_any]
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true, and_assoc]

theorem fn_iff {r : Modules.DeclRef} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    (FnTy.fn r ts cs fs).holdsName = false ↔
      (∀ t ∈ ts, t.holdsName = false) ∧ (∀ c ∈ cs, c.holdsName = false) ∧
        ∀ f ∈ fs, f.holdsName = false := by
  rw [FnTy.holdsName, types_any, fns_any]
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true, and_assoc]

theorem const_subst {ρ : List CArg} {a : CArg} (h : a.holdsName = false)
    (actuals : ∀ c ∈ ρ, c.holdsName = false) : (a.subst ρ).holdsName = false := by
  induction a with
  | lit => rfl
  | named => exact absurd h (by simp [CArg.holdsName])
  | param k =>
    rw [CArg.subst, List.getD_eq_getElem?_getD]
    cases get : ρ[k]? with
    | none => rfl
    | some c => exact actuals c (List.mem_of_getElem? get)
  | op o x y ihx ihy =>
    rw [CArg.holdsName, Bool.or_eq_false_iff] at h
    have both : ((x.subst ρ).holdsName || (y.subst ρ).holdsName) = false :=
      Bool.or_eq_false_iff.mpr ⟨ihx h.1, ihy h.2⟩
    rw [CArg.subst]
    generalize CArg.subst ρ x = x' at both ⊢
    generalize CArg.subst ρ y = y' at both ⊢
    cases x' <;> cases y' <;> try exact both
    rename_i lx ly
    show CArg.holdsName (match CArg.foldOp o lx ly with
      | some v => CArg.lit v
      | none => CArg.op o (.lit lx) (.lit ly)) = false
    cases CArg.foldOp o lx ly <;> rfl

theorem subst {σ : List Ty} {ρ : List CArg} {φ : List FnTy} (types : ∀ t ∈ σ, t.holdsName = false)
    (consts : ∀ c ∈ ρ, c.holdsName = false) (fns : ∀ f ∈ φ, f.holdsName = false) :
    (∀ t : Ty, t.holdsName = false → (t.subst σ ρ φ).holdsName = false) ∧
      ∀ f : FnTy, f.holdsName = false → (f.subst σ ρ φ).holdsName = false := by
  refine tyFnInduction (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
  · intro d ts cs fs iht ihf h
    obtain ⟨ht, hc, hf⟩ := named_iff.mp h
    rw [Ty.subst, substList_eq_map, fnSubstList_eq_map, named_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
      exact iht u hu (ht u hu)
    · intro c mem
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
      exact const_subst (hc v hv) consts
    · intro f mem
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
      exact ihf g hg (hf g hg)
  · intro k _
    rw [Ty.subst, List.getD_eq_getElem?_getD]
    cases get : σ[k]? with
    | none => rfl
    | some t => exact types t (List.mem_of_getElem? get)
  · intro b t ih h
    rw [Ty.holdsName] at h
    rw [Ty.subst, Ty.holdsName]
    exact ih h
  · intro k _
    rw [FnTy.subst, List.getD_eq_getElem?_getD]
    cases get : φ[k]? with
    | none => rfl
    | some f => exact fns f (List.mem_of_getElem? get)
  · intro r ts cs fs iht ihf h
    obtain ⟨ht, hc, hf⟩ := fn_iff.mp h
    rw [FnTy.subst, substList_eq_map, fnSubstList_eq_map, fn_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
      exact iht u hu (ht u hu)
    · intro c mem
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
      exact const_subst (hc v hv) consts
    · intro f mem
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
      exact ihf g hg (hf g hg)

/-- Function arguments nested in nominal types count here, even though they
have no effect on the layout. -/
theorem parts (xs : List Argument)
    (names : ∀ x ∈ xs, ∀ c, Subterm x (.constant c) → c.holdsName = false) :
    Ty.holdsNameList (typeParts xs) = false ∧
    (constants xs).any CArg.holdsName = false ∧
    FnTy.holdsNameList (fnParts xs) = false := by
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs =>
    have rest := parts xs (fun y hy => names y (List.mem_cons_of_mem _ hy))
    have head := names x List.mem_cons_self
    cases x with
    | nominal d args =>
      obtain ⟨ts, cs, fs⟩ := parts args
        (fun y hy c part => head c (.nominal d args y _ hy part))
      refine ⟨?_, rest.2⟩
      change (Ty.holdsName (.named d (typeParts args) (constants args) (fnParts args)) ||
        Ty.holdsNameList (typeParts xs)) = false
      rw [Ty.holdsName, ts, cs, fs, rest.1] <;> rfl
    | function r args =>
      obtain ⟨ts, cs, fs⟩ := parts args
        (fun y hy c part => head c (.function r args y _ hy part))
      refine ⟨rest.1, rest.2.1, ?_⟩
      change (FnTy.holdsName (.fn r (typeParts args) (constants args) (fnParts args)) ||
        FnTy.holdsNameList (fnParts xs)) = false
      rw [FnTy.holdsName, ts, cs, fs, rest.2.2] <;> rfl
    | constant c =>
      refine ⟨rest.1, ?_, rest.2.2⟩
      change (c.holdsName || (constants xs).any CArg.holdsName) = false
      rw [head c (.self _), rest.2.1] <;> rfl
    | _ => exact rest
termination_by sizeOf xs

theorem part {b : Argument} {t : Ty} (proj : typePart b = some t)
    (names : ∀ c, Subterm b (.constant c) → c.holdsName = false) : t.holdsName = false := by
  have all := (parts [b] fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact names).1
  exact types_iff.mp all t (PartTypes.typeParts_mem List.mem_cons_self proj)

#print axioms parts
#print axioms subst

end Kernel.L3.Nameless
