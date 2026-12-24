import Whitefoot.TypeProof.Domains

/-! # Substitution of type and const arguments

Composition needs scope in the inner substitution. Out of scope, getD
would leave a parameter in place for the outer substitution to read.
-/

namespace Kernel.L3

variable {n c : Nat} {inv : Inventory} {σ : List Ty} {ρ : List CArg} {φ : List FnTy}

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

theorem namedInList_eq (ts : List Ty) :
    Ty.namedInList ts = ts.flatMap Ty.namedIn := by
  induction ts <;> simp [Ty.namedInList, *]

theorem paramsInList_eq (ts : List Ty) :
    Ty.paramsInList ts = ts.flatMap Ty.paramsIn := by
  induction ts <;> simp [Ty.paramsInList, *]

private theorem fnArgsList_eq (ts : List Ty) : Ty.fnArgsList ts = ts.flatMap Ty.fnArgs := by
  induction ts <;> simp [Ty.fnArgsList, *]

private theorem fnParamsList_eq (ts : List Ty) : Ty.fnParamsList ts = ts.flatMap Ty.fnParams := by
  induction ts <;> simp [Ty.fnParamsList, *]

private theorem fnFnParamsList_eq (fs : List FnTy) :
    FnTy.fnParamsList fs = fs.flatMap FnTy.fnParams := by
  induction fs <;> simp [FnTy.fnParamsList, *]

theorem appliedTys_iff {ts : List Ty} : AppliedTys inv ts ↔ ∀ t ∈ ts, AppliedIn inv t := by
  induction ts <;> simp [AppliedTys, *]

theorem appliedFns_iff {fs : List FnTy} : AppliedFns inv fs ↔ ∀ g ∈ fs, AppliedFn inv g := by
  induction fs <;> simp [AppliedFns, *]

theorem scopedTys_iff {ts : List Ty} : ScopedTys n c ts ↔ ∀ t ∈ ts, ScopedIn n c t := by
  induction ts <;> simp [ScopedTys, *]

theorem scopedFns_iff {fs : List FnTy} : ScopedFns n c fs ↔ ∀ g ∈ fs, ScopedFn n c g := by
  induction fs <;> simp [ScopedFns, *]

theorem applied_named {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    Applied inv (.named id ts cs fs) ↔
      Arity inv id ts cs fs ∧ (∀ t ∈ ts, Applied inv t) ∧ ∀ g ∈ fs, AppliedFn inv g := by
  simp only [Applied, Inventory.Applies, Ty.namedIn, namedInList_eq, Ty.withArgs, withArgsList_eq,
    Ty.fnArgs, fnArgsList_eq, List.mem_cons, List.mem_append, List.mem_flatMap]
  constructor
  · intro h
    refine ⟨h.2.2.1 id ts cs fs (.inl rfl), fun t ht => ?_, fun g hg => h.2.2.2 g (.inl hg)⟩
    exact ⟨fun x hx => h.1 x (.inr ⟨t, ht, hx⟩),
      fun x hx => h.2.1 x (.inr ⟨t, ht, hx⟩),
      fun i us ds gs hu => h.2.2.1 i us ds gs (.inr ⟨t, ht, hu⟩),
      fun g hg => h.2.2.2 g (.inr ⟨t, ht, hg⟩)⟩
  · rintro ⟨arity, args, fns⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x (rfl | ⟨t, ht, hx⟩)
      · obtain ⟨d, hd, ht, hc, _⟩ := arity
        refine ⟨d, hd, ht.symm, ?_⟩
        exact hc.elim Or.inr (fun e => .inl (by simp [e.1]))
      · exact (args t ht).1 x hx
    · rintro x (rfl | ⟨t, ht, hx⟩)
      · trivial
      · exact (args t ht).2.1 x hx
    · rintro i us ds gs (e | ⟨t, ht, hx⟩)
      · cases e
        exact arity
      · exact (args t ht).2.2.1 i us ds gs hx
    · rintro g (hg | ⟨t, ht, hg⟩)
      · exact fns g hg
      · exact (args t ht).2.2.2 g hg

theorem scoped_named {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    Scoped n c (.named id ts cs fs) ↔
      (∀ t ∈ ts, Scoped n c t) ∧ (∀ a ∈ cs, ConstScoped c a) ∧ ∀ g ∈ fs, ScopedFn n c g := by
  simp only [Scoped, Ty.paramsIn, paramsInList_eq, Ty.withArgs, withArgsList_eq,
    Ty.fnArgs, fnArgsList_eq, List.mem_cons, List.mem_append, List.mem_flatMap]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, h.2.1 id ts cs fs (.inl rfl), fun g hg => h.2.2 g (.inl hg)⟩
    exact ⟨fun j hj => h.1 j ⟨t, ht, hj⟩,
      fun i us ds gs hu => h.2.1 i us ds gs (.inr ⟨t, ht, hu⟩),
      fun g hg => h.2.2 g (.inr ⟨t, ht, hg⟩)⟩
  · rintro ⟨args, consts, fns⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro j ⟨t, ht, hj⟩
      exact (args t ht).1 j hj
    · rintro i us ds gs (e | ⟨t, ht, hx⟩)
      · cases e
        exact consts
      · exact (args t ht).2.1 i us ds gs hx
    · rintro g (hg | ⟨t, ht, hg⟩)
      · exact fns g hg
      · exact (args t ht).2.2 g hg

theorem scoped_run {b : Bool} {t : Ty} : Scoped n c (.run b t) ↔ Scoped n c t := by
  simp [Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]

theorem applied_run {b : Bool} {t : Ty} : Applied inv (.run b t) ↔ Applied inv t := by
  simp [Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Ty.fnArgs]

theorem applied_in {t : Ty} : AppliedIn inv t ↔ Applied inv t := by
  induction t using tyInduction with
  | int | float | unit | param =>
    simp [AppliedIn, Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Ty.fnArgs]
  | run b t ih => rw [AppliedIn, applied_run, ih]
  | named id ts cs fs ih =>
    rw [AppliedIn, applied_named, appliedTys_iff, appliedFns_iff]
    exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun t => forall_congr' fun ht => ih t ht

theorem scoped_in {t : Ty} : ScopedIn n c t ↔ Scoped n c t := by
  induction t using tyInduction with
  | int | float | unit | param =>
    simp [ScopedIn, Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]
  | run b t ih => rw [ScopedIn, scoped_run, ih]
  | named id ts cs fs ih =>
    rw [ScopedIn, scoped_named, scopedTys_iff, scopedFns_iff]
    exact and_congr_left fun _ => forall_congr' fun t => forall_congr' fun ht => ih t ht

theorem applied_fn {r : Modules.DeclRef} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    AppliedFn inv (.fn r ts cs fs) ↔ (∀ t ∈ ts, Applied inv t) ∧ ∀ g ∈ fs, AppliedFn inv g := by
  rw [AppliedFn, appliedTys_iff, appliedFns_iff]
  exact and_congr_left fun _ => forall_congr' fun _ => forall_congr' fun _ => applied_in

theorem scoped_fn {r : Modules.DeclRef} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    ScopedFn n c (.fn r ts cs fs) ↔
      (∀ t ∈ ts, Scoped n c t) ∧ (∀ a ∈ cs, ConstScoped c a) ∧ ∀ g ∈ fs, ScopedFn n c g := by
  rw [ScopedFn, scopedTys_iff, scopedFns_iff]
  exact and_congr_left fun _ => forall_congr' fun _ => forall_congr' fun _ => scoped_in

theorem mem_fnParams_named {k : Nat} {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} :
    k ∈ (Ty.named id ts cs fs).fnParams ↔
      (∃ t ∈ ts, k ∈ t.fnParams) ∨ ∃ g ∈ fs, k ∈ g.fnParams := by
  simp [Ty.fnParams, fnParamsList_eq, fnFnParamsList_eq]

theorem mem_fnParams_fn {k : Nat} {r : Modules.DeclRef} {ts : List Ty} {cs : List CArg}
    {fs : List FnTy} :
    k ∈ (FnTy.fn r ts cs fs).fnParams ↔
      (∃ t ∈ ts, k ∈ t.fnParams) ∨ ∃ g ∈ fs, k ∈ g.fnParams := by
  simp [FnTy.fnParams, fnParamsList_eq, fnFnParamsList_eq]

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

private theorem substs_comp (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    (∀ t : Ty, Scoped σ.length ρ.length t → (∀ k ∈ t.fnParams, k < φ.length) →
      (t.subst σ ρ φ).subst ts cs fs = t.subst (σ.map (Ty.subst ts cs fs)) (ρ.map (CArg.subst cs))
        (φ.map (FnTy.subst ts cs fs))) ∧
    ∀ g : FnTy, ScopedFn σ.length ρ.length g → (∀ k ∈ g.fnParams, k < φ.length) →
      (g.subst σ ρ φ).subst ts cs fs = g.subst (σ.map (Ty.subst ts cs fs)) (ρ.map (CArg.subst cs))
        (φ.map (FnTy.subst ts cs fs)) := by
  apply tyFnInduction
  case int | float | unit => intros; rfl
  case param =>
    intro j h _
    exact map_getD (Ty.subst ts cs fs) (xs := σ) (h.1 j (by simp [Ty.paramsIn])) (.param j)
  case fnParam =>
    intro j _ h
    exact map_getD (FnTy.subst ts cs fs) (xs := φ) (h j (by simp [FnTy.fnParams])) (.param j)
  case run =>
    intro b t ih h k
    simp only [Ty.subst, ih (scoped_run.mp h) k]
  case named =>
    intro d us ds gs iht ihf h k
    obtain ⟨args, consts, fns⟩ := scoped_named.mp h
    simp only [Ty.subst, substList_eq_map, fnSubstList_eq_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun u hu =>
        iht u hu (args u hu) fun j hj => k j (mem_fnParams_named.mpr (.inl ⟨u, hu, hj⟩))
    · exact List.map_congr_left fun a ha => constSubst_comp cs (consts a ha)
    · exact List.map_congr_left fun g hg =>
        ihf g hg (fns g hg) fun j hj => k j (mem_fnParams_named.mpr (.inr ⟨g, hg, hj⟩))
  case fn =>
    intro r us ds gs iht ihf h k
    obtain ⟨args, consts, fns⟩ := scoped_fn.mp h
    simp only [FnTy.subst, substList_eq_map, fnSubstList_eq_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun u hu =>
        iht u hu (args u hu) fun j hj => k j (mem_fnParams_fn.mpr (.inl ⟨u, hu, hj⟩))
    · exact List.map_congr_left fun a ha => constSubst_comp cs (consts a ha)
    · exact List.map_congr_left fun g hg =>
        ihf g hg (fns g hg) fun j hj => k j (mem_fnParams_fn.mpr (.inr ⟨g, hg, hj⟩))

theorem subst_comp (ts : List Ty) (cs : List CArg) (fs : List FnTy) {t : Ty}
    (h : Scoped σ.length ρ.length t) (k : ∀ k ∈ t.fnParams, k < φ.length) :
    (t.subst σ ρ φ).subst ts cs fs =
      t.subst (σ.map (Ty.subst ts cs fs)) (ρ.map (CArg.subst cs)) (φ.map (FnTy.subst ts cs fs)) :=
  (substs_comp ts cs fs).1 t h k

private theorem substs_no_fns (φ ψ : List FnTy) :
    (∀ t : Ty, (∀ k ∈ t.fnParams, False) → t.subst σ ρ φ = t.subst σ ρ ψ) ∧
    ∀ g : FnTy, (∀ k ∈ g.fnParams, False) → g.subst σ ρ φ = g.subst σ ρ ψ := by
  apply tyFnInduction
  case int | float | unit | param => intros; rfl
  case fnParam =>
    intro j none
    exact (none j (by simp [FnTy.fnParams])).elim
  case run =>
    intro b t ih none
    simp only [Ty.subst, ih none]
  case named =>
    intro d us ds gs iht ihf none
    simp only [Ty.subst, substList_eq_map, fnSubstList_eq_map]
    rw [List.map_congr_left fun u hu => iht u hu fun k hk => none k (mem_fnParams_named.mpr (.inl ⟨u, hu, hk⟩)),
      List.map_congr_left fun g hg => ihf g hg fun k hk => none k (mem_fnParams_named.mpr (.inr ⟨g, hg, hk⟩))]
  case fn =>
    intro r us ds gs iht ihf none
    simp only [FnTy.subst, substList_eq_map, fnSubstList_eq_map]
    rw [List.map_congr_left fun u hu => iht u hu fun k hk => none k (mem_fnParams_fn.mpr (.inl ⟨u, hu, hk⟩)),
      List.map_congr_left fun g hg => ihf g hg fun k hk => none k (mem_fnParams_fn.mpr (.inr ⟨g, hg, hk⟩))]

/-- A type that names no function parameter takes no function argument. -/
theorem subst_no_fns (φ ψ : List FnTy) {t : Ty} (none : ∀ k ∈ t.fnParams, False) :
    t.subst σ ρ φ = t.subst σ ρ ψ :=
  (substs_no_fns φ ψ).1 t none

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

private theorem scoped_substs (args : ∀ u ∈ σ, Scoped n c u) (consts : ∀ a ∈ ρ, ConstScoped c a)
    (fns : ∀ g ∈ φ, ScopedFn n c g) :
    (∀ t : Ty, Scoped σ.length ρ.length t → Scoped n c (t.subst σ ρ φ)) ∧
    ∀ g : FnTy, ScopedFn σ.length ρ.length g → ScopedFn n c (g.subst σ ρ φ) := by
  apply tyFnInduction
  case int | float | unit =>
    intros
    simp [Ty.subst, Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]
  case param =>
    intro j h
    exact args _ (getD_mem (h.1 j (by simp [Ty.paramsIn])) (.param j))
  case fnParam =>
    intro j _
    by_cases hj : j < φ.length
    · exact fns _ (getD_mem hj (.param j))
    · simp only [FnTy.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
        Option.getD_none, ScopedFn]
  case run =>
    intro b t ih h
    exact scoped_run.mpr (ih (scoped_run.mp h))
  case named =>
    intro d us ds gs iht ihf h
    obtain ⟨types, vals, funs⟩ := scoped_named.mp h
    rw [Ty.subst, substList_eq_map, fnSubstList_eq_map, scoped_named]
    refine ⟨?_, ?_, ?_⟩
    · rintro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact iht v hv (types v hv)
    · rintro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (vals b hb).subst consts
    · rintro g hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      exact ihf b hb (funs b hb)
  case fn =>
    intro r us ds gs iht ihf h
    obtain ⟨types, vals, funs⟩ := scoped_fn.mp h
    rw [FnTy.subst, substList_eq_map, fnSubstList_eq_map, scoped_fn]
    refine ⟨?_, ?_, ?_⟩
    · rintro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact iht v hv (types v hv)
    · rintro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (vals b hb).subst consts
    · rintro g hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      exact ihf b hb (funs b hb)

theorem Scoped.subst {t : Ty} (h : Scoped σ.length ρ.length t)
    (args : ∀ u ∈ σ, Scoped n c u) (consts : ∀ a ∈ ρ, ConstScoped c a)
    (fns : ∀ g ∈ φ, ScopedFn n c g) : Scoped n c (t.subst σ ρ φ) :=
  (scoped_substs args consts fns).1 t h

theorem ScopedFn.subst {g : FnTy} (h : ScopedFn σ.length ρ.length g)
    (args : ∀ u ∈ σ, Scoped n c u) (consts : ∀ a ∈ ρ, ConstScoped c a)
    (fns : ∀ g ∈ φ, ScopedFn n c g) : ScopedFn n c (g.subst σ ρ φ) :=
  (scoped_substs args consts fns).2 g h

private theorem applied_substs (args : ∀ u ∈ σ, Applied inv u) (ρ : List CArg)
    (fns : ∀ g ∈ φ, AppliedFn inv g) :
    (∀ t : Ty, Applied inv t → Applied inv (t.subst σ ρ φ)) ∧
    ∀ g : FnTy, AppliedFn inv g → AppliedFn inv (g.subst σ ρ φ) := by
  apply tyFnInduction
  case int | float | unit => intros; assumption
  case param =>
    intro j h
    by_cases hj : j < σ.length
    · exact args _ (getD_mem hj (.param j))
    · simpa only [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
        Option.getD_none] using h
  case fnParam =>
    intro j h
    by_cases hj : j < φ.length
    · exact fns _ (getD_mem hj (.param j))
    · simpa only [FnTy.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
        Option.getD_none] using h
  case run =>
    intro b t ih h
    exact applied_run.mpr (ih (applied_run.mp h))
  case named =>
    intro d us ds gs iht ihf h
    obtain ⟨⟨decl, found, types, vals, funs⟩, sub, fsub⟩ := applied_named.mp h
    rw [Ty.subst, substList_eq_map, fnSubstList_eq_map, applied_named]
    refine ⟨⟨decl, found, by simpa using types, ?_, by simpa using funs⟩, ?_, ?_⟩
    · rcases vals with hc | ⟨rfl, runtime⟩
      · exact .inl (by simpa using hc)
      · exact .inr ⟨rfl, runtime⟩
    · rintro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact iht v hv (sub v hv)
    · rintro g hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      exact ihf b hb (fsub b hb)
  case fn =>
    intro r us ds gs iht ihf h
    obtain ⟨sub, fsub⟩ := applied_fn.mp h
    rw [FnTy.subst, substList_eq_map, fnSubstList_eq_map, applied_fn]
    constructor
    · rintro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact iht v hv (sub v hv)
    · rintro g hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
      exact ihf b hb (fsub b hb)

theorem Applied.subst {t : Ty} (h : Applied inv t) (args : ∀ u ∈ σ, Applied inv u)
    (ρ : List CArg) (fns : ∀ g ∈ φ, AppliedFn inv g) : Applied inv (t.subst σ ρ φ) :=
  (applied_substs args ρ fns).1 t h

theorem AppliedFn.subst {g : FnTy} (h : AppliedFn inv g) (args : ∀ u ∈ σ, Applied inv u)
    (ρ : List CArg) (fns : ∀ g ∈ φ, AppliedFn inv g) : AppliedFn inv (g.subst σ ρ φ) :=
  (applied_substs args ρ fns).2 g h

theorem mem_insertSorted (i j : Nat) (xs : List Nat) :
    i ∈ insertSorted j xs ↔ i = j ∨ i ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons a xs ih =>
    rw [insertSorted]
    split
    · simp
    · split
      · rename_i e
        simp [e]
      · simp only [List.mem_cons, ih]
        exact or_left_comm

theorem mem_unionSorted (i : Nat) (xs ys : List Nat) :
    i ∈ unionSorted xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons n xs ih =>
    change i ∈ unionSorted xs (insertSorted n ys) ↔ _
    rw [ih, mem_insertSorted, List.mem_cons, or_assoc, or_left_comm]

end Kernel.L3
