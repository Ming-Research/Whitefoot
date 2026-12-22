import Whitefoot.TypeProof.Interface
import Whitefoot.TypeProof.PartTypes

/-! # Decisions for the properties of a type

A summary records local refusals and the parameters still to be checked.
Each iterate accepts every type that satisfies the reachability definition.
At a fixed point acceptance propagates along every step of that definition.
Neither direction needs a finite set of instantiated types.
-/

namespace Kernel
open L3

namespace Capabilities

private theorem mem_insert (i j : Nat) (xs : List Nat) :
    i ∈ insertSorted j xs ↔ i = j ∨ i ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [insertSorted]
    split
    · simp
    · split
      · rename_i e
        subst j
        simp
      · simp only [List.mem_cons, ih, or_left_comm]

private theorem mem_union (i : Nat) (xs ys : List Nat) :
    i ∈ unionSorted xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  unfold unionSorted
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, mem_insert, List.mem_cons]
    exact or_left_comm.trans or_assoc.symm

private def Good (s : Summary) (G : Nat → Prop) : Prop :=
  s.hit = false ∧ ∀ i ∈ s.needs, G i

private theorem good_join (s t : Summary) (G : Nat → Prop) :
    Good (s.join t) G ↔ Good s G ∧ Good t G := by
  simp only [Good, Summary.join, Bool.or_eq_false_iff, mem_union]
  exact ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨a, fun i hi => h i (.inl hi)⟩, ⟨b, fun i hi => h i (.inr hi)⟩⟩,
    fun ⟨⟨a, h⟩, ⟨b, k⟩⟩ => ⟨⟨a, b⟩, fun i hi => hi.elim (h i) (k i)⟩⟩

private theorem good_fold {α : Type} (xs : List α) (f : α → Summary) (s : Summary)
    (G : Nat → Prop) :
    Good (xs.foldl (fun a x => a.join (f x)) s) G ↔ Good s G ∧ ∀ x ∈ xs, Good (f x) G := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, good_join, List.forall_mem_cons, and_assoc]

private def Args (ts : List Ty) (H : Ty → Prop) (j : Nat) : Prop :=
  ∀ t, ts[j]? = some t → H t

private theorem args_congr {ts : List Ty} {A B : Ty → Prop}
    (h : ∀ t ∈ ts, A t ↔ B t) : Args ts A = Args ts B := by
  funext j
  apply propext
  exact ⟨fun a t e => (h t (List.mem_of_getElem? e)).mp (a t e),
    fun b t e => (h t (List.mem_of_getElem? e)).mpr (b t e)⟩

variable {P : Follow} {inv : Inventory} {S : Table}

private def Eval (P : Follow) (inv : Inventory) (S : Table) (G : Nat → Prop) (t : Ty) : Prop :=
  Good (sumTy P inv S t) G

private theorem eval_param (j : Nat) (G : Nat → Prop) :
    Eval P inv S G (.param j) ↔ G j := by simp [Eval, sumTy, Good]

private theorem eval_named (id : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) (G : Nat → Prop) :
    Eval P inv S G (.named id ts cs fs) ↔
      Good (S.get (id, capOf cs)) (Args ts (Eval P inv S G)) := by
  have ls : sumList P inv S ts = ts.map (sumTy P inv S) := by
    induction ts <;> simp [sumList, *]
  unfold Eval
  rw [sumTy, Summary.compose, ls, good_fold]
  have arg (j : Nat) :
      Good ((ts.map (sumTy P inv S)).getD j {}) G ↔
        Args ts (fun t => Good (sumTy P inv S t) G) j := by
    cases h : ts[j]? <;> simp [Args, List.getD_eq_getElem?_getD, h, Good]
  simp only [arg]
  simp only [Good, List.not_mem_nil, false_implies, implies_true, and_true]

private theorem eval_congr {n c : Nat} {G H : Nat → Prop} {t : Ty}
    (scope : Scoped n c t) (agree : ∀ j, j < n → (G j ↔ H j)) :
    Eval P inv S G t ↔ Eval P inv S H t := by
  induction t using tyInduction with
  | param j => rw [eval_param, eval_param, agree j (scope.1 j (by simp [Ty.paramsIn]))]
  | named d ts cs fs ih =>
    rw [eval_named, eval_named, args_congr (A := Eval P inv S G) (B := Eval P inv S H)
      (ts := ts) (fun u hu => ih u hu ((scoped_named.mp scope).1 u hu))]
  | _ => simp [Eval, sumTy, Good]

/-- For these columns the presence of a capacity matters. Its zero flags
can change under substitution without changing any of the answers. -/
private def Uniform (S : Table) : Prop :=
  ∀ (id : DeclId) (cs ds : List CArg), cs.length = ds.length → ∀ G,
    Good (S.get (id, capOf cs)) G ↔ Good (S.get (id, capOf ds)) G

private def Column (P : Follow) : Prop :=
  P ∈ [copyFollow, dropFollow, eqFollow, constFollow, layoutFollow]

private theorem eval_subst (col : Column P) (same : Uniform S)
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (G : Nat → Prop) (t : Ty) :
    Eval P inv S G (t.subst σ ρ φ) ↔
      Eval P inv S (fun j => Eval P inv S G (σ.getD j (.param j))) t := by
  induction t using tyInduction with
  | param j => rw [eval_param, Ty.subst]
  | named id ts cs fs ih =>
    rw [Ty.subst, substList_eq_map, eval_named, eval_named, same id _ cs (List.length_map ..)]
    have args : Args (ts.map (Ty.subst σ ρ φ)) (Eval P inv S G) =
        Args ts (fun t => Eval P inv S G (t.subst σ ρ φ)) := by
      funext j
      cases e : ts[j]? <;> simp [Args, e]
    rw [args, args_congr ih]
  | run b e _ =>
    simp only [Column, List.mem_cons, List.not_mem_nil, or_false] at col
    rcases col with rfl | rfl | rfl | rfl | rfl <;> cases b <;> simp [Ty.subst, Eval, sumTy, Good] <;> rfl
  | _ => simp [Ty.subst, Eval, sumTy, Good]

private def params (n : Nat) : List Ty := (List.range n).map Ty.param

private def fnParams (n : Nat) : List FnTy := (List.range n).map FnTy.param

private theorem eval_params (col : Column P) (same : Uniform S)
    (n : Nat) (cs : List CArg) (fs : List FnTy) (G : Nat → Prop) (t : Ty) :
    Eval P inv S G (t.subst (params n) cs fs) ↔ Eval P inv S G t := by
  have get (j : Nat) : (params n).getD j (.param j) = .param j := by
    by_cases h : j < n
    · simp [params, List.getD_eq_getElem?_getD, h]
    · simp [params, List.getD_eq_getElem?_getD, Nat.le_of_not_gt h]
  rw [eval_subst col same]
  simp only [get, eval_param]

private theorem eval_actual (col : Column P) (same : Uniform S)
    (ts : List Ty) (cs : List CArg) (fs : List FnTy) (G : Nat → Prop) {t : Ty} {nc : Nat}
    (scope : Scoped ts.length nc t) :
    Eval P inv S G (t.subst ts cs fs) ↔ Eval P inv S (Args ts (Eval P inv S G)) t := by
  rw [eval_subst col same]
  apply eval_congr scope
  intro j hj
  simp [Args, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-! ## The keys read by a query -/

private theorem mem_masks (zs : List Bool) (n : Nat) :
    zs ∈ allMasks n ↔ zs.length = n := by
  induction n generalizing zs with
  | zero => simp [allMasks]
  | succ n ih =>
    cases zs with
    | nil => simp [allMasks]
    | cons z zs => cases z <;> simp [allMasks, ih]

private theorem mem_caps (cs : List CArg) (n : Nat) :
    capOf cs ∈ capsOf n ↔ cs.length = 0 ∨ cs.length = n := by
  cases cs <;> cases n <;> simp [capOf, capsOf, mem_masks]

private theorem mem_keys (id : DeclId) (cs : List CArg) :
    (id, capOf cs) ∈ keys inv ↔
      ∃ d, (id, d) ∈ inv.decls ∧ (cs.length = 0 ∨ cs.length = d.cparams) := by
  simp [keys, mem_caps]
  exact ⟨fun ⟨_, d, m, l, rfl⟩ => ⟨d, m, l⟩, fun ⟨d, m, l⟩ => ⟨id, d, m, l, rfl⟩⟩

theorem rep_length (cs : List CArg) : (capArgs (capOf cs)).length = cs.length := by
  cases cs <;> simp [capOf, capArgs]

theorem row_length (inv : Inventory) (id : DeclId) (ts us : List Ty)
    {cs ds : List CArg} {fs gs : List FnTy} (len : cs.length = ds.length) :
    rowOf inv (.named id ts cs fs) = rowOf inv (.named id us ds gs) := by
  have row : namedRow id cs = namedRow id ds := by
    cases cs <;> cases ds <;> try contradiction
    · rfl
    · unfold namedRow
      split <;> first | rfl | (split <;> first | rfl | contradiction | simp_all)
  simp only [rowOf, row]

private theorem mapped_get (ks : List (DeclId × Cap)) (f : DeclId × Cap → Summary)
    (k : DeclId × Cap) :
    Table.get (ks.map fun i => (i, f i)) k = if k ∈ ks then f k else {} := by
  induction ks with
  | nil => simp [Table.get]
  | cons i is ih =>
    by_cases h : i = k
    · subst i
      simp [Table.get]
    · simpa [Table.get, h, Ne.symm h] using ih

theorem key_of_arity {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (ar : Arity inv id ts cs fs) : (id, capOf cs) ∈ keys inv := by
  obtain ⟨d, hd, _, hc, _⟩ := ar
  exact (mem_keys id cs).mpr ⟨d, find_mem hd, hc.elim Or.inr (fun h => .inl (by rw [h.1]; rfl))⟩

/-! ## The same immediate parts at formal and actual arguments -/

/-- Each step on either side reads the same template, once in the
instance and once at the key that the round visits. -/
private def Steps (inv : Inventory) (ts : List Ty) (cs ds : List CArg) (fs gs : List FnTy) (nc : Nat)
    (xs ys : List Ty) : Prop :=
  ∃ us : List Ty, (∀ u ∈ us, Applied inv u ∧ Scoped ts.length nc u) ∧
    xs = us.map (Ty.subst ts cs fs) ∧ ys = us.map (Ty.subst (params ts.length) ds gs)

private theorem empty_steps {ts : List Ty} {cs ds : List CArg} {fs gs : List FnTy} {nc : Nat} :
    Steps inv ts cs ds fs gs nc [] [] := ⟨[], by simp⟩

private theorem head_steps (program : ProgramInventory inv) (ts : List Ty) (cs ds : List CArg) (fs gs : List FnTy)
    (nc : Nat) (entry : Bool) :
    let wrap := fun (t : Ty) => if entry then t.option else t
    Steps inv ts cs ds fs gs nc ((ts.take 1).map wrap) (((params ts.length).take 1).map wrap) := by
  dsimp only
  cases ts with
  | nil => exact empty_steps
  | cons x xs =>
    have param : Applied inv (.param 0) ∧ Scoped (x :: xs).length nc (.param 0) := by
      simp [Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Scoped, Ty.paramsIn, Ty.fnArgs]
    cases entry with
    | false => exact ⟨[.param 0], by simpa using param, rfl,
        by simp [params, List.range_succ_eq_map, Ty.subst, List.getD_eq_getElem?_getD]⟩
    | true =>
      have ar : Arity inv (.prelude "Option") [.param 0] [] [] := by
        have shape : (inv.find? (.prelude "Option")).map (fun d => (d.tparams.length, d.cparams, d.fparams)) =
            some (1, 0, 0) := by
          obtain ⟨_, eq⟩ := program
          unfold Inventory.find?
          rw [eq]
          rfl
        obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp shape
        obtain ⟨one, rest⟩ := Prod.mk.inj e
        obtain ⟨zero, none⟩ := Prod.mk.inj rest
        exact ⟨d, hd, one.symm, .inl zero.symm, none.symm⟩
      have ok : Applied inv (Ty.param 0).option ∧ Scoped (x :: xs).length nc (Ty.param 0).option :=
        ⟨applied_named.mpr ⟨ar, by simpa using param.1, by simp⟩,
          scoped_named.mpr ⟨by simpa using param.2, by simp, by simp⟩⟩
      exact ⟨[(Ty.param 0).option], by simpa using ok, rfl, by simp [params, List.range_succ_eq_map,
        Ty.option, Ty.prelude, Ty.subst, Ty.substList, FnTy.substList, List.getD_eq_getElem?_getD]⟩

private theorem first_steps (program : ProgramInventory inv) (ts : List Ty) (cs ds : List CArg) (fs gs : List FnTy)
    (nc : Nat) :
    Steps inv ts cs ds fs gs nc (ts.take 1) ((params ts.length).take 1) := by
  simpa using head_steps program ts cs ds fs gs nc false

private theorem paired_steps (col : Column P) (decls : Declarations inv)
    {id : DeclId} {d : Decl} {ts : List Ty} {cs ds : List CArg} {fs gs : List FnTy}
    (hd : inv.find? id = some d) (arity : ts.length = d.tparams.length)
    (len : cs.length = ds.length) :
    Steps inv ts cs ds fs gs d.cparams (P.steps inv (.named id ts cs fs))
      (P.steps inv (.named id (params ts.length) ds gs)) := by
  have row := row_length inv id ts (params ts.length) (fs := fs) (gs := gs) len
  have owned : Steps inv ts cs ds fs gs d.cparams (ownedStepTys inv (.named id ts cs fs))
      (ownedStepTys inv (.named id (params ts.length) ds gs)) := by
    have fields : Steps inv ts cs ds fs gs d.cparams (declFieldTys inv (.named id ts cs fs) ts cs fs)
        (declFieldTys inv (.named id (params ts.length) ds gs) (params ts.length) ds gs) := by
      refine ⟨d.allFields.map Field.ty, ?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
        rw [arity]
        obtain ⟨app, scope, _⟩ := decls.2.2.2 id d (find_mem hd) f hf
        exact ⟨app, scope⟩
      all_goals simp [declFieldTys, Inventory.declOf, hd, List.map_map, Function.comp_def]
    rw [ownedStepTys, ownedStepTys, row]
    cases (rowOf inv (.named id (params ts.length) ds gs)).parts <;>
      first | exact fields | exact empty_steps | exact first_steps decls.1 ts cs ds fs gs d.cparams
            | exact head_steps decls.1 ts cs ds fs gs d.cparams true
  have state : Steps inv ts cs ds fs gs d.cparams (stateStepTys inv (.named id ts cs fs))
      (stateStepTys inv (.named id (params ts.length) ds gs)) := by
    unfold stateStepTys
    rw [row]
    cases (rowOf inv (.named id (params ts.length) ds gs)).drop <;>
      first | exact empty_steps | exact first_steps decls.1 ts cs ds fs gs d.cparams
  simp only [Column, List.mem_cons, List.not_mem_nil, or_false] at col
  rcases col with rfl | rfl | rfl | rfl | rfl
  · exact owned
  · obtain ⟨us, hu, a, b⟩ := owned
    obtain ⟨vs, hv, c, e⟩ := state
    refine ⟨us ++ vs, ?_, ?_, ?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (hu t) (hv t)
    all_goals simp only [dropFollow, dropStepTys, List.map_append, a, b, c, e]
  · exact owned
  · exact owned
  · change Steps inv ts cs ds fs gs d.cparams (layoutStepTys inv _) (layoutStepTys inv _)
    unfold layoutStepTys
    rw [row]
    cases (rowOf inv (.named id (params ts.length) ds gs)).layout <;>
      first | exact owned | exact empty_steps | exact first_steps decls.1 ts cs ds fs gs d.cparams

private def Local (P : Follow) (inv : Inventory) (ctx : List Bound) : Ty → Prop
  | .param j => P.paramHit (boundOf ctx j) = false
  | t => P.hitAt inv t = false

private def Safe (P : Follow) (inv : Inventory) (ctx : List Bound) (t : Ty) : Prop :=
  ∀ u, Reach (P.steps inv) t u → Local P inv ctx u

private def grants (P : Follow) (ctx : List Bound) (j : Nat) : Prop :=
  P.paramHit (boundOf ctx j) = false

private theorem same_hit (col : Column P) (inv : Inventory) (id : DeclId) (ts us : List Ty)
    {cs ds : List CArg} {fs gs : List FnTy} (len : cs.length = ds.length) :
    P.hitAt inv (.named id ts cs fs) = P.hitAt inv (.named id us ds gs) := by
  have row := row_length inv id ts us (fs := fs) (gs := gs) len
  simp only [Column, List.mem_cons, List.not_mem_nil, or_false] at col
  rcases col with rfl | rfl | rfl | rfl | rfl <;>
    simp only [copyFollow, dropFollow, eqFollow, constFollow, layoutFollow, copyLocal, dropLocal, eqLocal,
      excludesConst, row, Inventory.modifierOf, Inventory.declOf]
  · cases (rowOf inv (.named id us ds gs)).copy <;> rfl
  · cases (rowOf inv (.named id us ds gs)).drop <;> rfl
  · cases (rowOf inv (.named id us ds gs)).eq <;> rfl

private theorem round_at {id : DeclId} {cs : List CArg} (mem : (id, capOf cs) ∈ keys inv)
    {d : Decl} (hd : inv.find? id = some d) (G : Nat → Prop) :
    Good ((round P inv S).get (id, capOf cs)) G ↔
      P.hitAt inv (.named id (params d.tparams.length) (capArgs (capOf cs)) (fnParams d.fparams)) = false ∧
      ∀ u ∈ P.steps inv (.named id (params d.tparams.length) (capArgs (capOf cs)) (fnParams d.fparams)),
        Eval P inv S G u := by
  unfold round
  rw [mapped_get, ite_eq_left mem, good_fold]
  simp [keyTy, hd, params, fnParams, Eval, Good]

private theorem all_map {α β : Type} (f : α → β) (xs : List α) (A : β → Prop) :
    (∀ y ∈ xs.map f, A y) ↔ ∀ x ∈ xs, A (f x) := by simp

private theorem uniform_round (col : Column P) (decls : Declarations inv) (same : Uniform S) :
    Uniform (round P inv S) := by
  intro id cs ds len G
  have iff : (id, capOf cs) ∈ keys inv ↔ (id, capOf ds) ∈ keys inv := by
    rw [mem_keys, mem_keys, len]
  by_cases h : (id, capOf cs) ∈ keys inv
  · obtain ⟨d, hd⟩ : ∃ d, inv.find? id = some d := by
      obtain ⟨d, hd, _⟩ := (mem_keys id cs).mp h
      unfold Inventory.find?
      cases hit : inv.decls.find? (·.1 == id) with
      | none => simpa using List.find?_eq_none.mp hit (id, d) hd
      | some p => exact ⟨p.2, rfl⟩
    have length : (capArgs (capOf cs)).length = (capArgs (capOf ds)).length := by
      rw [rep_length, rep_length, len]
    have n : (params d.tparams.length).length = d.tparams.length := by simp [params]
    obtain ⟨us, _, left, right⟩ := paired_steps (fs := fnParams d.fparams)
      (gs := fnParams d.fparams) col decls hd n length
    rw [round_at h hd, round_at (iff.mp h) hd]
    simp only [n] at right
    rw [same_hit col inv id _ (params d.tparams.length) (fs := fnParams d.fparams)
      (gs := fnParams d.fparams) length, left, right]
    simp only [all_map, eval_params col same]
  · have k := mt iff.mpr h
    unfold round
    rw [mapped_get, mapped_get, ite_eq_right h, ite_eq_right k]

/-- From a key at its representative arguments, recover the templates
that each actual step instantiates. -/
private theorem unfold_key (col : Column P) (decls : Declarations inv) (same : Uniform S)
    {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} (ar : Arity inv id ts cs fs) :
    ∃ (us : List Ty) (nc : Nat),
      (∀ u ∈ us, Applied inv u ∧ Scoped ts.length nc u) ∧
      P.steps inv (.named id ts cs fs) = us.map (Ty.subst ts cs fs) ∧
      ∀ G, Good ((round P inv S).get (id, capOf cs)) G ↔
        P.hitAt inv (.named id ts cs fs) = false ∧ ∀ u ∈ us, Eval P inv S G u := by
  have mem := key_of_arity ar
  obtain ⟨d, hd, n, _⟩ := ar
  have len := (rep_length cs).symm
  obtain ⟨us, ok, actual, formal⟩ := paired_steps (gs := fnParams d.fparams) col decls hd n len
  refine ⟨us, d.cparams, ok, actual, ?_⟩
  intro G
  rw [round_at mem hd, ← n, ← same_hit col inv id ts (params ts.length) (fs := fs)
    (gs := fnParams d.fparams) len, formal]
  simp only [all_map, eval_params col same]

/-! ## No iterate rejects a type satisfying the reachability condition -/

private def Respects (P : Follow) (inv : Inventory) (ctx : List Bound) (S : Table) : Prop :=
  ∀ id ts cs fs, Applied inv (.named id ts cs fs) → Safe P inv ctx (.named id ts cs fs) →
    Good (S.get (id, capOf cs)) (Args ts (Safe P inv ctx))

variable {ctx : List Bound}

/-- Lift a property of the table's keys through nested arguments. The
environment may already satisfy a parameter whose type is never read. -/
private theorem lift_safe (col : Column P) (same : Uniform S) (res : Respects P inv ctx S)
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (G : Nat → Prop)
    (arg : ∀ j, Safe P inv ctx (σ.getD j (.param j)) → G j)
    (t : Ty) (app : Applied inv (t.subst σ ρ φ)) (safe : Safe P inv ctx (t.subst σ ρ φ)) :
    Eval P inv S G t := by
  induction t using tyInduction with
  | param j => exact (eval_param j G).mpr (arg j safe)
  | named id ts cs fs ih =>
    rw [Ty.subst, substList_eq_map] at app safe
    have key := res _ _ _ _ app safe
    rw [eval_named, same id cs (cs.map (CArg.subst ρ)) (by simp)]
    refine ⟨key.1, ?_⟩
    intro j hj u get
    have get' : (ts.map (Ty.subst σ ρ φ))[j]? = some (u.subst σ ρ φ) := by simp [get]
    exact ih u (List.mem_of_getElem? get) ((applied_named.mp app).2.1 _ (List.mem_of_getElem? get'))
      (key.2 j hj _ get')
  | run b t _ =>
    have h := safe _ (.refl _)
    simp only [Column, List.mem_cons, List.not_mem_nil, or_false] at col
    rcases col with rfl | rfl | rfl | rfl | rfl <;> cases b <;>
      simp only [Eval, sumTy, Good, List.not_mem_nil, false_implies, implies_true, and_true] <;> exact h
  | _ =>
    simp only [Eval, sumTy, Good, List.not_mem_nil, false_implies, implies_true, and_true]
    exact safe _ (.refl _)

private theorem respects_round (col : Column P) (decls : Declarations inv)
    (same : Uniform S) (res : Respects P inv ctx S) : Respects P inv ctx (round P inv S) := by
  intro id ts cs fs app safe
  obtain ⟨ar, args, fns⟩ := applied_named.mp app
  obtain ⟨us, _, ok, steps, summary⟩ := unfold_key col decls same ar
  refine (summary _).mpr ⟨safe _ (.refl _), ?_⟩
  intro u hu
  refine lift_safe col same res ts cs fs _ ?_ u ((ok u hu).1.subst args cs fns) ?_
  · intro j h t get
    simpa only [List.getD_eq_getElem?_getD, get, Option.getD_some] using h
  · have edge : u.subst ts cs fs ∈ P.steps inv (.named id ts cs fs) := by
      rw [steps]
      exact List.mem_map_of_mem hu
    exact fun v path => safe v (.step _ _ _ edge path)

private theorem iterates (col : Column P) (decls : Declarations inv) (ctx : List Bound)
    (n : Nat) (S : Table) (same : Uniform S) (res : Respects P inv ctx S) :
    let T := iterateRounds (round P inv) n S
    Uniform T ∧ Respects P inv ctx T := by
  induction n generalizing S with
  | zero => exact ⟨same, res⟩
  | succ n ih =>
    simp only [iterateRounds]
    split
    · exact ⟨same, res⟩
    · exact ih _ (uniform_round col decls same) (respects_round col decls same res)

private theorem computed (col : Column P) (decls : Declarations inv) (ctx : List Bound) :
    Uniform (summaries P inv) ∧ Respects P inv ctx (summaries P inv) := by
  have empty (k : DeclId × Cap) : (initTable inv).get k = ({} : Summary) := by
    unfold initTable
    rw [mapped_get]
    simp
  apply iterates col decls ctx
  · intro id cs ds _ G
    rw [empty, empty]
  · intro id ts cs fs _ _
    rw [empty]
    simp [Good]

/-! ## A fixed point propagates acceptance along every actual step -/

private theorem propagate (col : Column P) (decls : Declarations inv)
    (same : Uniform S) (fixed : round P inv S = S) {t : Ty} (app : Applied inv t)
    {G : Nat → Prop} (pass : Eval P inv S G t) :
    (match t with | .param j => G j | _ => P.hitAt inv t = false) ∧
      ∀ u ∈ P.steps inv t, Applied inv u ∧ Eval P inv S G u := by
  cases t with
  | named id ts cs fs =>
    obtain ⟨ar, args, fns⟩ := applied_named.mp app
    obtain ⟨us, _, ok, steps, summary⟩ := unfold_key col decls same ar
    rw [eval_named] at pass
    simp only [fixed] at summary
    obtain ⟨here, below⟩ := (summary _).mp pass
    refine ⟨here, ?_⟩
    rw [steps]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ⟨(ok u hu).1.subst args cs fns, (eval_actual col same ts cs fs _ (ok u hu).2).mpr (below u hu)⟩
  | param j =>
    refine ⟨(eval_param j _).mp pass, ?_⟩
    simp only [Column, List.mem_cons, List.not_mem_nil, or_false] at col
    rcases col with rfl | rfl | rfl | rfl | rfl <;> intro u h <;> cases h
  | _ =>
    refine ⟨pass.1, ?_⟩
    simp only [Column, List.mem_cons, List.not_mem_nil, or_false] at col
    rcases col with rfl | rfl | rfl | rfl | rfl <;> intro u h <;>
      first
      | cases h
      | (simp only [layoutFollow, layoutStepTys] at h
         generalize (rowOf inv _).layout = c at h
         cases c <;> cases h)

/-- A layout path out through a formal parameter requires that argument's pair.
Use an arbitrary predicate on parameters, since layout has no local refusal. -/
theorem layout_needs (fp : SummaryFixedPoint) (decls : Declarations inv)
    {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {j : Nat}
    (app : Applied inv (.named id ts cs fs))
    (path : Reach (layoutStepTys inv) (.named id ((List.range ts.length).map Ty.param) cs fs) (.param j)) :
    j < ts.length ∧ j ∈ ((summaries layoutFollow inv).get (id, capOf cs)).needs := by
  let R := summaries layoutFollow inv
  let G := fun i => i < ts.length ∧ i ∈ (R.get (id, capOf cs)).needs
  have col : Column layoutFollow := by simp [Column]
  have same := (computed col decls []).1
  have fixed : round layoutFollow inv R = R :=
    (fp.1 _ _ _ _ ((fp.2 inv decls).1 _ col)).1
  have down {t u} (h : Reach (layoutStepTys inv) t u) (a : Applied inv t)
      (e : Eval layoutFollow inv R G t) : Eval layoutFollow inv R G u := by
    induction h with
    | refl => exact e
    | step t v u edge _ ih =>
      obtain ⟨av, ev⟩ := (propagate col decls same fixed a e).2 v edge
      exact ih av ev
  obtain ⟨ar, _, fns⟩ := applied_named.mp app
  have generic : Applied inv (.named id (params ts.length) cs fs) := by
    apply applied_named.mpr
    obtain ⟨d, hd, n, c⟩ := ar
    refine ⟨⟨d, hd, by simpa [params] using n, c⟩, ?_, fns⟩
    simp [params, Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Ty.fnArgs]
  have bit := (computed col decls []).2 id ts cs fs app (by
    intro u _
    cases u <;> rfl)
  apply (eval_param (P := layoutFollow) (inv := inv) (S := R) j G).mp
  apply down path generic
  rw [eval_named]
  refine ⟨bit.1, ?_⟩
  intro i hi t get
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
  have bound : i < ts.length := by simpa using lt
  simp only [List.getElem_map, List.getElem_range] at eq
  subst t
  exact (eval_param _ _).mpr ⟨bound, hi⟩

private theorem decision (fp : SummaryFixedPoint) (col : Column P) (decls : Declarations inv) :
    round P inv (summaries P inv) = summaries P inv ∧
    ∀ ctx t, Applied inv t → ((!reaches P inv ctx t) = true ↔ Safe P inv ctx t) := by
  have fixed : round P inv (summaries P inv) = summaries P inv :=
    (fp.1 _ _ _ _ ((fp.2 inv decls).1 P col)).1
  refine ⟨fixed, ?_⟩
  intro ctx t app
  obtain ⟨same, res⟩ := computed col decls ctx
  have interp : (!reaches P inv ctx t) = true ↔ Eval P inv (summaries P inv) (grants P ctx) t := by
    simp [reaches, Eval, Good, grants]
  rw [interp]
  clear interp
  constructor
  · intro pass u path
    induction path with
    | refl t =>
      have h := (propagate col decls same fixed app pass).1
      cases t <;> exact h
    | step _ v _ edge _ ih =>
      obtain ⟨av, pv⟩ := (propagate col decls same fixed app pass).2 v edge
      exact ih av pv
  · intro safe
    induction t using tyInduction with
    | named id ts cs fs ih =>
      rw [eval_named]
      have key := res _ _ _ _ app safe
      refine ⟨key.1, ?_⟩
      intro j hj u hu
      have mem := List.mem_of_getElem? hu
      exact ih u mem ((applied_named.mp app).2.1 u mem) (key.2 j hj u hu)
    | param j => exact (eval_param j _).mpr (safe _ (.refl _))
    | _ =>
      simp only [Eval, sumTy, Good, List.not_mem_nil, false_implies, implies_true, and_true]
      exact safe _ (.refl _)

end Capabilities
open Capabilities

theorem copyDecides_of (fp : SummaryFixedPoint) : CopyDecides := by
  intro inv decls
  obtain ⟨fixed, decide⟩ := decision fp (P := copyFollow) (by simp [Column]) decls
  refine ⟨fixed, fun ctx _ t app => (decide ctx t app.1).trans ?_⟩
  have local_ok (u : Ty) : Local copyFollow inv ctx u ↔ copyLocal inv ctx u = true := by
    cases u with
    | param j => simp [Local, copyFollow, copyLocal, rowOf, Rows.param]
    | _ => simp [Local, copyFollow, copyLocal] <;> split <;> first | rfl | contradiction
  simp only [Safe, local_ok]
  rfl

theorem dropDecides_of (fp : SummaryFixedPoint) : DropDecides := by
  intro inv decls
  obtain ⟨fixed, decide⟩ := decision fp (P := dropFollow) (by simp [Column]) decls
  refine ⟨fixed, fun ctx _ t app => (decide ctx t app.1).trans ?_⟩
  have local_ok (u : Ty) : Local dropFollow inv ctx u ↔ dropLocal inv ctx u = true := by
    cases u with
    | param j => simp [Local, dropFollow, dropLocal, rowOf, Rows.param]
    | _ => simp [Local, dropFollow, dropLocal] <;> split <;> first | rfl | contradiction
  simp only [Safe, local_ok]
  rfl

theorem eqTypeDecides_of (fp : SummaryFixedPoint) : EqTypeDecides := by
  intro inv decls
  obtain ⟨fixed, decide⟩ := decision fp (P := eqFollow) (by simp [Column]) decls
  refine ⟨fixed, fun ctx _ t app => (decide ctx t app.1).trans ?_⟩
  have local_ok (u : Ty) : Local eqFollow inv ctx u ↔ eqLocal inv ctx u = true := by
    cases u with
    | param j => simp [Local, eqFollow, eqLocal, rowOf, Rows.param]
    | _ => simp [Local, eqFollow, eqLocal] <;> split <;> first | rfl | contradiction
  simp only [Safe, local_ok]
  rfl

theorem constAdmittedDecides_of (fp : SummaryFixedPoint) : ConstAdmittedDecides := by
  intro inv decls
  obtain ⟨fixed, decide⟩ := decision fp (P := constFollow) (by simp [Column]) decls
  refine ⟨fixed, fun t app => (decide [] t app).trans ?_⟩
  have local_ok (u : Ty) :
      Local constFollow inv [] u ↔ (rowOf inv u).placement.admits .constItem = true := by
    cases u <;> simp [Local, constFollow, excludesConst, rowOf, Rows.param, PlacementCell.admits]
  simp only [Safe, local_ok]
  rfl

theorem boundGrantsCapability_of (fp : SummaryFixedPoint) : BoundGrantsCapability := by
  intro inv ctx nc t decls app
  exact ⟨((copyDecides_of fp inv decls).2 ctx nc t app).mp,
    ((dropDecides_of fp inv decls).2 ctx nc t app).mp,
    ((eqTypeDecides_of fp inv decls).2 ctx nc t app).mp⟩

/-! ## Bound checks inside a written type -/

namespace Capabilities

mutual
theorem eq_ty (x y : Ty) (h : x.beq y = true) : x = y := by
  cases x <;> cases y <;> simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h <;>
    try contradiction
  · rcases h with ⟨rfl, rfl⟩
    rfl
  · rw [h]
  · rfl
  · rcases h with ⟨⟨⟨rfl, same⟩, rfl⟩, fns⟩
    rw [eq_tys _ _ same, eq_fns _ _ fns]
  · rw [h]
  · rw [h.1, eq_ty _ _ h.2]

theorem eq_tys (xs ys : List Ty) (h : Ty.beqList xs ys = true) : xs = ys := by
  cases xs <;> cases ys <;> simp only [Ty.beqList, Bool.and_eq_true] at h <;>
    first | contradiction | rfl | rw [eq_ty _ _ h.1, eq_tys _ _ h.2]

theorem eq_fn (x y : FnTy) (h : x.beq y = true) : x = y := by
  cases x <;> cases y <;> simp only [FnTy.beq, Bool.and_eq_true, beq_iff_eq] at h <;>
    try contradiction
  · rw [h]
  · rcases h with ⟨⟨⟨rfl, same⟩, rfl⟩, fns⟩
    rw [eq_tys _ _ same, eq_fns _ _ fns]

theorem eq_fns (xs ys : List FnTy) (h : FnTy.beqList xs ys = true) : xs = ys := by
  cases xs <;> cases ys <;> simp only [FnTy.beqList, Bool.and_eq_true] at h <;>
    first | contradiction | rfl | rw [eq_fn _ _ h.1, eq_fns _ _ h.2]
end

private theorem checked_arg {inv : Inventory} {ctx : List Bound} {site : Modules.Site} {t : Ty}
    (ok : instantiationFaults inv ctx site t = []) :
    ∀ x ∈ t.withArgs, instantiationFaults inv ctx site x = [] := by
  induction t using tyInduction with
  | named d ts cs fs ih =>
    rw [Ty.withArgs, List.forall_mem_cons, withArgsList_eq]
    refine ⟨ok, ?_⟩
    have sub : instantiationFaultsList inv ctx site ts = [] := by
      rw [instantiationFaults, List.append_eq_nil_iff] at ok
      exact ok.2
    have all (xs : List Ty) (h : instantiationFaultsList inv ctx site xs = []) :
        ∀ y ∈ xs, instantiationFaults inv ctx site y = [] := by
      induction xs with
      | nil => simp
      | cons u us rest =>
        rw [instantiationFaultsList, List.append_eq_nil_iff] at h
        exact List.forall_mem_cons.mpr ⟨h.1, rest h.2⟩
    intro x hx
    obtain ⟨y, hy, mem⟩ := List.mem_flatMap.mp hx
    exact ih y hy (all ts sub y hy) x mem
  | run b e ih =>
    rw [Ty.withArgs, List.forall_mem_cons]
    exact ⟨ok, ih (by rwa [instantiationFaults] at ok)⟩
  | _ => simpa [Ty.withArgs] using ok

private theorem in_zip {bs : List Bound} {ts : List Ty} {b : Bound} {a : Ty} {k : Nat}
    (hb : bs[k]? = some b) (ha : ts[k]? = some a) : (b, a) ∈ bs.zip ts := by
  induction k generalizing bs ts with
  | zero =>
    cases bs <;> cases ts <;> simp at hb ha ⊢
    exact .inl ⟨hb.symm, ha.symm⟩
  | succ k ih =>
    cases bs <;> cases ts <;> simp at hb ha
    exact List.mem_cons_of_mem _ (ih hb ha)

end Capabilities

theorem instantiationPreservesWellFormed : InstantiationPreservesWellFormed := by
  intro inv ctx nc site t _ _ ok x hx d ts cs fs decl eq hd k b a hb ha
  have checks := checked_arg ok x hx
  rw [eq_ty _ _ eq, instantiationFaults, List.append_eq_nil_iff] at checks
  have own := checks.1
  simp only [hd] at own
  split at own
  · contradiction
  · have check := List.filterMap_eq_nil_iff.mp own (b, a) (in_zip hb ha)
    simpa using check

end Kernel
