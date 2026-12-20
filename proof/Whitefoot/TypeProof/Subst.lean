import Whitefoot.TypeProof.Domains

/-! # Substitution of type and const arguments

Composition needs scope in the inner substitution. Out of scope, getD
would leave a parameter in place for the outer substitution to read.
-/

namespace Kernel.L3

variable {n c : Nat} {inv : Inventory} {σ : List Ty} {ρ : List CArg}

/-- Structural induction with one hypothesis per type argument. -/
theorem tyInduction {P : Ty → Prop}
    (int : ∀ b s, P (.int b s)) (float : ∀ b, P (.float b)) (unit : P .unit)
    (named : ∀ d ts cs, (∀ t ∈ ts, P t) → P (.named d ts cs))
    (param : ∀ j, P (.param j)) (run : ∀ b t, P t → P (.run b t)) (t : Ty) : P t :=
  @Ty.rec P (fun ts => ∀ x ∈ ts, P x) int float unit named param run
    (fun _ h => nomatch h)
    (fun _ _ ih rest y h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ ih) (rest y)) t

/-- Structural comparison distinguishes the entire instance, including
the arguments inside its type arguments. -/
theorem ty_beq_iff (a b : Ty) : a.beq b = true ↔ a = b := by
  induction a using tyInduction generalizing b with
  | named id ts cs ih =>
    have lists (us : List Ty) : Ty.beqList ts us = true ↔ ts = us := by
      induction ts generalizing us with
      | nil => cases us <;> simp [Ty.beqList]
      | cons t ts rest =>
        have tail := rest (fun x hx => ih x (List.mem_cons_of_mem _ hx))
        cases us <;> simp [Ty.beqList, ih t List.mem_cons_self, tail]
    cases b <;> simp [Ty.beq, lists, and_assoc]
  | run p e ih => cases b <;> simp [Ty.beq, ih]
  | _ => cases b <;> simp [Ty.beq]

theorem substList_eq_map (σ : List Ty) (ρ : List CArg) (ts : List Ty) :
    Ty.substList σ ρ ts = ts.map (Ty.subst σ ρ) := by
  induction ts <;> simp [Ty.substList, *]

/-- Row selection distinguishes an omitted capacity from a supplied one.
Substitution changes only the arguments themselves. -/
theorem namedRow_map (i : DeclId) (ds : List CArg) (f : CArg → CArg) :
    namedRow i (ds.map f) = namedRow i ds := by
  cases ds with
  | nil => rfl
  | cons a as =>
    rw [List.map_cons]
    unfold namedRow
    split <;> first | rfl | (split <;> first | rfl | contradiction | simp_all)

private theorem namedInList_eq (ts : List Ty) :
    Ty.namedInList ts = ts.flatMap Ty.namedIn := by
  induction ts <;> simp [Ty.namedInList, *]

private theorem paramsInList_eq (ts : List Ty) :
    Ty.paramsInList ts = ts.flatMap Ty.paramsIn := by
  induction ts <;> simp [Ty.paramsInList, *]

theorem withArgsList_eq (ts : List Ty) :
    Ty.withArgsList ts = ts.flatMap Ty.withArgs := by
  induction ts <;> simp [Ty.withArgsList, *]

def Arity (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg) : Prop :=
  ∃ d, inv.find? id = some d ∧ ts.length = d.tparams.length ∧
    (cs.length = d.cparams ∨ (cs = [] ∧ RuntimeForm id))

theorem applied_named {id : DeclId} {ts : List Ty} {cs : List CArg} :
    Applied inv (.named id ts cs) ↔ Arity inv id ts cs ∧ ∀ t ∈ ts, Applied inv t := by
  simp only [Applied, Inventory.Applies, Ty.namedIn, namedInList_eq, Ty.withArgs, withArgsList_eq,
    List.mem_cons, List.mem_flatMap]
  constructor
  · intro h
    refine ⟨h.2.2 id ts cs (.inl rfl), fun t ht => ?_⟩
    exact ⟨fun x hx => h.1 x (.inr ⟨t, ht, hx⟩),
      fun x hx => h.2.1 x (.inr ⟨t, ht, hx⟩),
      fun i us ds hu => h.2.2 i us ds (.inr ⟨t, ht, hu⟩)⟩
  · rintro ⟨arity, args⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x (rfl | ⟨t, ht, hx⟩)
      · obtain ⟨d, hd, ht, hc⟩ := arity
        refine ⟨d, hd, ht.symm, ?_⟩
        exact hc.elim Or.inr (fun e => .inl (by simp [e.1]))
      · exact (args t ht).1 x hx
    · rintro x (rfl | ⟨t, ht, hx⟩)
      · trivial
      · exact (args t ht).2.1 x hx
    · rintro i us ds (e | ⟨t, ht, hx⟩)
      · cases e
        exact arity
      · exact (args t ht).2.2 i us ds hx

theorem scoped_named {id : DeclId} {ts : List Ty} {cs : List CArg} :
    Scoped n c (.named id ts cs) ↔
      (∀ t ∈ ts, Scoped n c t) ∧ ∀ a ∈ cs, ConstScoped c a := by
  simp only [Scoped, Ty.paramsIn, paramsInList_eq, Ty.withArgs, withArgsList_eq,
    List.mem_cons, List.mem_flatMap]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, h.2 id ts cs (.inl rfl)⟩
    exact ⟨fun j hj => h.1 j ⟨t, ht, hj⟩,
      fun i us ds hu => h.2 i us ds (.inr ⟨t, ht, hu⟩)⟩
  · rintro ⟨args, consts⟩
    constructor
    · rintro j ⟨t, ht, hj⟩
      exact (args t ht).1 j hj
    · rintro i us ds (e | ⟨t, ht, hx⟩)
      · cases e
        exact consts
      · exact (args t ht).2 i us ds hx

theorem scoped_run {b : Bool} {t : Ty} : Scoped n c (.run b t) ↔ Scoped n c t := by
  simp [Scoped, Ty.paramsIn, Ty.withArgs]

theorem applied_run {b : Bool} {t : Ty} : Applied inv (.run b t) ↔ Applied inv t := by
  simp [Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs]

private theorem map_getD {α : Type} (f : α → α) {xs : List α} {j : Nat} (hj : j < xs.length)
    (d : α) : f (xs.getD j d) = (xs.map f).getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some]

theorem getD_mem {α : Type} {xs : List α} {j : Nat} (hj : j < xs.length) (d : α) :
    xs.getD j d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

theorem constSubst_comp (cs : List CArg) {a : CArg} (h : ConstScoped ρ.length a) :
    (a.subst ρ).subst cs = a.subst (ρ.map (CArg.subst cs)) := by
  induction a with
  | lit | named => rfl
  | param j => exact map_getD (CArg.subst cs) (xs := ρ) (j := j) h (.param j)
  | op o a b left right =>
    rw [ConstScoped] at h
    simp only [CArg.subst, ← left h.1, ← right h.2]
    generalize CArg.subst ρ a = x
    generalize CArg.subst ρ b = y
    cases x <;> cases y <;> try rfl
    -- A pair of literals either folds once or remains the same operation.
    rename_i x y
    simp only [CArg.subst]
    cases e : CArg.foldOp o x y with
    | none => simp [CArg.subst, e]
    | some v => rfl

theorem subst_comp (ts : List Ty) (cs : List CArg) {t : Ty} (h : Scoped σ.length ρ.length t) :
    (t.subst σ ρ).subst ts cs =
      t.subst (σ.map (Ty.subst ts cs)) (ρ.map (CArg.subst cs)) := by
  induction t using tyInduction with
  | int | float | unit => rfl
  | param j =>
    exact map_getD (Ty.subst ts cs) (xs := σ) (h.1 j (by simp [Ty.paramsIn])) (.param j)
  | run b t ih => simp only [Ty.subst, ih (scoped_run.mp h)]
  | named d us ds ih =>
    obtain ⟨args, consts⟩ := scoped_named.mp h
    simp only [Ty.subst, substList_eq_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun u hu => ih u hu (args u hu)
    · exact List.map_congr_left fun a ha => constSubst_comp cs (consts a ha)

theorem ConstScoped.subst {a : CArg} (h : ConstScoped ρ.length a)
    (args : ∀ b ∈ ρ, ConstScoped c b) : ConstScoped c (a.subst ρ) := by
  induction a with
  | lit | named => trivial
  | param j => exact args _ (getD_mem (xs := ρ) (j := j) h (.param j))
  | op o a b left right =>
    rw [ConstScoped] at h
    have ha := left h.1
    have hb := right h.2
    rw [CArg.subst]
    generalize CArg.subst ρ a = x at ha ⊢
    generalize CArg.subst ρ b = y at hb ⊢
    cases x <;> cases y <;> try exact ⟨ha, hb⟩
    repeat' split
    all_goals simp [ConstScoped]

theorem Scoped.subst {t : Ty} (h : Scoped σ.length ρ.length t)
    (args : ∀ u ∈ σ, Scoped n c u) (consts : ∀ a ∈ ρ, ConstScoped c a) :
    Scoped n c (t.subst σ ρ) := by
  induction t using tyInduction with
  | int | float | unit => simp [Ty.subst, Scoped, Ty.paramsIn, Ty.withArgs]
  | param j => exact args _ (getD_mem (h.1 j (by simp [Ty.paramsIn])) (.param j))
  | run b t ih => exact scoped_run.mpr (ih (scoped_run.mp h))
  | named d us ds ih =>
    obtain ⟨types, vals⟩ := scoped_named.mp h
    rw [Ty.subst, substList_eq_map, scoped_named]
    constructor
    · rintro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact ih v hv (types v hv)
    · rintro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (vals b hb).subst consts

theorem Applied.subst {t : Ty} (h : Applied inv t) (args : ∀ u ∈ σ, Applied inv u)
    (ρ : List CArg) : Applied inv (t.subst σ ρ) := by
  induction t using tyInduction with
  | int | float | unit => exact h
  | param j =>
    by_cases hj : j < σ.length
    · exact args _ (getD_mem hj (.param j))
    · simpa only [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
        Option.getD_none] using h
  | run b t ih => exact applied_run.mpr (ih (applied_run.mp h))
  | named d us ds ih =>
    obtain ⟨⟨decl, found, types, vals⟩, sub⟩ := applied_named.mp h
    rw [Ty.subst, substList_eq_map, applied_named]
    refine ⟨⟨decl, found, by simpa using types, ?_⟩, ?_⟩
    · rcases vals with hc | ⟨rfl, runtime⟩
      · exact .inl (by simpa using hc)
      · exact .inr ⟨rfl, runtime⟩
    · rintro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact ih v hv (sub v hv)

end Kernel.L3
