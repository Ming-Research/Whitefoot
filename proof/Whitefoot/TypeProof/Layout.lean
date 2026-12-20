import Whitefoot.TypeProof.Capabilities
import Whitefoot.TypeProof.FixedPoint

/-! # Layout ceilings and allocation sizes

The direct walk substitutes fields at every step. The scoped evaluator
calculates argument pairs separately and consults them only on a path
that reaches the corresponding parameter.
-/

namespace Kernel
open L3

theorem allocSizeTotal : AllocSizeTotal := by
  constructor
  · intro target count stride
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right (Nat.not_le_of_lt h)⟩
  · intro target block lengths
    constructor
    · intro n h
      simp only [segmentsSize] at h
      split at h
      · split at h
        · exact ⟨(SizeOutcome.size.inj h).symm, SizeOutcome.size.inj h ▸ ‹_ ≤ target›⟩
        · contradiction
      · contradiction
    · intro h
      unfold segmentsSize
      rw [ite_eq_right (Nat.not_le_of_lt h)]

namespace LayoutProof

private abbrev Pair := Nat × Nat
private abbrev Aligned (p : Pair) : Prop := 0 < p.2 ∧ p.1 % p.2 = 0

private theorem rounded (x a : Nat) (ha : 0 < a) : Aligned (roundUp x a, a) := by
  simp [Aligned, roundUp, Nat.ne_of_gt ha, ha]

private theorem exactRound (x a : Nat) (ha : 0 < a) (hx : x % a = 0) :
    roundUp x a = x := by
  have eq := Nat.div_add_mod' x a
  rw [hx, Nat.add_zero] at eq
  have q : (x + a - 1) / a = x / a := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [roundUp, ite_eq_right (Nat.ne_of_gt ha), q, eq]

private def addPair (acc p : Pair) : Pair :=
  (roundUp acc.1 p.2 + p.1, max acc.2 p.2)

private theorem aligned_seq (ps : List Pair) : Aligned (seqRule ps) := by
  have pos (xs : List Pair) (p : Pair) (h : 0 < p.2) : 0 < (xs.foldl addPair p).2 := by
    induction xs generalizing p with
    | nil => exact h
    | cons x xs ih => exact ih _ (Nat.lt_of_lt_of_le h (Nat.le_max_left p.2 x.2))
  exact rounded _ _ (pos ps (0,1) (by decide))

private theorem repeated (n size a : Nat) (ha : 0 < a) (hs : size % a = 0) :
    seqRule (List.replicate n (size, a)) = (n * size, if n = 0 then 1 else a) := by
  have step (k j : Nat) :
      (List.replicate k (size,a)).foldl addPair (j * size,a) = ((j + k) * size,a) := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons, addPair]
      have h : j * size % a = 0 := by
        rw [Nat.mul_mod, hs, Nat.mul_zero, Nat.zero_mod]
      simp only [exactRound _ _ ha h, Nat.max_eq_left (Nat.le_refl a), ← Nat.succ_mul]
      rw [ih, show j + 1 + k = j + (k + 1) by omega]
  cases n with
  | zero => simp [seqRule, roundUp]
  | succ n =>
    have fold : (List.replicate (n+1) (size,a)).foldl addPair (0,1) = ((n+1)*size,a) := by
      rw [List.replicate_succ, List.foldl_cons, addPair]
      simpa [exactRound 0 a ha (Nat.zero_mod a), Nat.max_eq_right ha, Nat.add_comm 1 n] using
        step n 1
    have h : (n+1)*size % a = 0 := by rw [Nat.mul_mod, hs, Nat.mul_zero, Nat.zero_mod]
    unfold seqRule
    change (roundUp ((List.replicate (n+1) (size,a)).foldl addPair (0,1)).1
      ((List.replicate (n+1) (size,a)).foldl addPair (0,1)).2,
      ((List.replicate (n+1) (size,a)).foldl addPair (0,1)).2) = _
    simp [fold, exactRound _ _ ha h]

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg}
  {t u : Ty} {p : Pair} {n : Nat}

/-- The three kinds of nominal row that can give a pair. -/
private def RowOK (r : TypeRow) : Prop :=
  match r.layout with
  | .pair s a => Aligned (s,a)
  | .fieldsInSequence => r.parts = .fieldsOwned
  | .tagThenPayloads => r.parts = .payloadFieldsOwned
  | .elementsRepeated | .elementsRepeatedThenWord | .elementsRepeatedThenTwoWords =>
    r.parts = .elementsOwned
  | _ => False

private theorem named_ok (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg) :
    RowOK (rowOf inv (.named id ts cs)) := by
  rw [rowOf]
  cases h : namedRow id cs with
  | some r =>
    dsimp only
    unfold namedRow at h
    split at h <;> (try split at h) <;> cases h <;> first | rfl | exact ⟨by decide, by decide⟩
  | none =>
    cases inv.find? id with
    | none => rfl
    | some d =>
      dsimp
      unfold classRow
      split <;> repeat' first | split | rfl | exact ⟨by decide, by decide⟩

private theorem leaf_ok (inv : Inventory) (t : Ty) {p : Pair}
    (h : (rowOf inv t).layout.pair? = some p) : Aligned p := by
  cases t with
  | named d ts cs =>
    have ok := named_ok inv d ts cs
    unfold RowOK at ok
    generalize (rowOf inv (.named d ts cs)).layout = cell at ok h
    cases cell <;> cases h
    exact ok
  | int b s | float b =>
    unfold rowOf at h
    split at h <;> first | contradiction | (cases h <;> unfold Aligned <;> decide)
  | run b _ => cases b <;> cases h
  | param => cases h
  | unit => cases h; unfold Aligned; decide

private theorem cell_ok {r : TypeRow} (ok : RowOK r) {d : Option Decl} {xs : List Ty}
    {e : Option Ty} {f : Ty → Option Pair}
    (h : cellPair r.layout d xs e cs f = some p) : Aligned p := by
  unfold RowOK at ok
  generalize r.layout = c at ok h
  cases c with
  | pair => cases h; exact ok
  | fieldsInSequence =>
    obtain ⟨ps, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact aligned_seq ps
  | tagThenPayloads =>
    change tagLayout d xs f = some p at h
    unfold tagLayout at h
    split at h
    · contradiction
    · split at h
      · cases h
        split <;> unfold Aligned <;> decide
      · obtain ⟨ps, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact aligned_seq _
  | elementsRepeated | elementsRepeatedThenWord | elementsRepeatedThenTwoWords =>
    simp only [cellPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact aligned_seq _
  | _ => contradiction

private theorem aligned_in (inv : Inventory) (R : Table) (n : Nat) (t : Ty) (p : Pair)
    (h : layoutIn inv R n [] t = some p) : Aligned p := by
  cases n with
  | zero => cases h
  | succ n =>
    cases t with
    | param j => simp [layoutIn, List.getD_eq_getElem?_getD] at h
    | named d ts cs =>
      rw [layoutIn] at h
      exact cell_ok (named_ok inv _ _ _) h
    | _ => exact leaf_ok inv _ h

end LayoutProof

theorem ceilingWellFormed : CeilingWellFormed := by
  intro inv t s a h
  unfold layoutOf at h
  exact LayoutProof.aligned_in inv _ _ t (s,a) h

namespace LayoutProof

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg}
  {t u : Ty} {p : Pair} {n : Nat}

private abbrev args (n : Nat) := (List.range n).map Ty.param

/-- The output of a cell given the pairs it actually reads. -/
private def assemble (c : LayoutCell) (decl : Option Decl) (cs : List CArg)
    (ps : List Pair) : Option Pair :=
  match c with
  | .pair s a => some (s,a)
  | .fieldsInSequence => some (seqRule ps)
  | .tagThenPayloads => decl.map fun d =>
    if ps.isEmpty then (if d.variants.length ≤ 2 then (1,1) else (4,4))
    else seqRule ((4,4) :: ps)
  | .elementsRepeated | .elementsRepeatedThenWord | .elementsRepeatedThenTwoWords => do
    let p ← ps.head?
    let k ← constCapacity cs
    let block := seqRule (List.replicate k p)
    pure (match c with
      | .elementsRepeatedThenWord => seqRule [block,(8,8)]
      | .elementsRepeatedThenTwoWords => seqRule [block,(8,8),(8,8)]
      | _ => block)
  | _ => none

private def node (inv : Inventory) (d : DeclId) (ts : List Ty) (cs : List CArg)
    (f : Ty → Option Pair) : Option Pair :=
  let t := Ty.named d ts cs
  ((layoutStepTys inv t).mapM f).bind (assemble (rowOf inv t).layout (inv.find? d) cs)

private theorem node_eq (inv : Inventory) (d : DeclId) (ts : List Ty) (cs : List CArg)
    (f : Ty → Option Pair) :
    node inv d ts cs f =
      cellPair (rowOf inv (.named d ts cs)).layout (inv.find? d)
        (ownedStepTys inv (.named d ts cs)) ts.head? cs f := by
  unfold node layoutStepTys
  dsimp only
  cases (rowOf inv (.named d ts cs)).layout with
  | fieldsInSequence =>
    rw [cellPair]
    cases (ownedStepTys inv (.named d ts cs)).mapM f <;> rfl
  | tagThenPayloads =>
    rw [cellPair, tagLayout.eq_def]
    cases inv.find? d <;> cases ownedStepTys inv (.named d ts cs) with
    | nil => rfl
    | cons x xs =>
      simp only [List.mapM_cons]
      cases f x <;> cases xs.mapM f <;> rfl
  | elementsRepeated | elementsRepeatedThenWord | elementsRepeatedThenTwoWords =>
    cases ts with
    | nil => rfl
    | cons x xs =>
      simp only [List.take_succ_cons, List.take_zero, List.mapM_cons, cellPair, List.head?_cons,
        show ∀ t : Ty, (some t).bind f = f t from fun _ => rfl]
      cases f x <;> rfl
  | _ => rfl

private theorem lists_agree {f g : Ty → Option Pair} {xs : List Ty} {ps : List Pair}
    (h : xs.mapM f = some ps)
    (agree : ∀ t ∈ xs, ∀ p, f t = some p → g t = some p) : xs.mapM g = some ps := by
  induction xs generalizing ps with
  | nil => exact h
  | cons t xs ih =>
    rw [List.mapM_cons] at h ⊢
    cases e : f t with
    | none => simp [e] at h
    | some p =>
      rw [agree t (by simp) p e]
      cases eq : xs.mapM f with
      | none => simp [e, eq] at h
      | some qs =>
        rw [ih eq (fun u hu => agree u (List.mem_cons_of_mem _ hu))]
        rwa [e, eq] at h

private theorem list_reads {f : Ty → Option Pair} {xs : List Ty} {ps : List Pair}
    (h : xs.mapM f = some ps) : ∀ t ∈ xs, ∃ p, f t = some p := by
  induction xs generalizing ps with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, bs, hb, _⟩ := h
    exact List.forall_mem_cons.mpr ⟨⟨a,ha⟩, ih hb⟩

private theorem node_agree {f g : Ty → Option Pair} (h : node inv id ts cs f = some p)
    (agree : ∀ t ∈ layoutStepTys inv (.named id ts cs), ∀ q, f t = some q → g t = some q) :
    node inv id ts cs g = some p := by
  obtain ⟨ps, hx, hp⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨ps, lists_agree hx agree, hp⟩

private theorem node_reads {f : Ty → Option Pair} (h : node inv id ts cs f = some p) :
    ∀ t ∈ layoutStepTys inv (.named id ts cs), ∃ q, f t = some q := by
  obtain ⟨_, hx, _⟩ := Option.bind_eq_some_iff.mp h
  exact list_reads hx

private theorem pair_named (inv : Inventory) (n : Nat) (id : DeclId) (ts : List Ty)
    (cs : List CArg) :
    layoutPair inv (n+1) (.named id ts cs) = node inv id ts cs (layoutPair inv n) := by
  rw [layoutPair, node_eq]

private theorem more (h : layoutPair inv n t = some p) {m : Nat} (le : n ≤ m) :
    layoutPair inv m t = some p := by
  induction n generalizing m t p with
  | zero => cases h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases t with
      | named d ts cs =>
        rw [pair_named] at h ⊢
        exact node_agree h fun _ _ _ hp => ih hp (by omega)
      | _ => exact h

/-- The unique successful result at any depth. -/
private noncomputable def raw (inv : Inventory) (t : Ty) : Option Pair := by
  classical
  exact if h : ∃ p, HasLayout inv t p then some h.choose else none

private theorem raw_iff : raw inv t = some p ↔ HasLayout inv t p := by
  unfold raw
  split
  · rename_i h
    constructor
    · intro e
      exact Option.some.inj e ▸ h.choose_spec
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := h.choose_spec
      exact (more hm (Nat.le_max_left m n)).symm.trans (more hn (Nat.le_max_right m n))
  · rename_i h
    exact ⟨(fun e => nomatch e), fun hp => (h ⟨_,hp⟩).elim⟩

private theorem common (xs : List Ty) :
    ∃ n, ∀ u ∈ xs, ∀ p, raw inv u = some p → layoutPair inv n u = some p := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hm⟩ := ih
    have one : ∃ n, ∀ p, raw inv x = some p → layoutPair inv n x = some p := by
      cases h : raw inv x with
      | none => exact ⟨0, by simp⟩
      | some a =>
        obtain ⟨n, hn⟩ := raw_iff.mp h
        exact ⟨n, fun p e => Option.some.inj e ▸ hn⟩
    obtain ⟨n, hn⟩ := one
    refine ⟨max m n, ?_⟩
    exact List.forall_mem_cons.mpr ⟨fun p e => more (hn p e) (Nat.le_max_right ..),
      fun u hu p e => more (hm u hu p e) (Nat.le_max_left ..)⟩

private theorem raw_node :
    raw inv (.named id ts cs) = some p ↔ node inv id ts cs (raw inv) = some p := by
  rw [raw_iff]
  constructor
  · rintro ⟨_ | n, h⟩
    · cases h
    rw [pair_named] at h
    exact node_agree h fun _ _ _ e => raw_iff.mpr ⟨n,e⟩
  · intro h
    obtain ⟨n, agree⟩ := common (inv := inv) (layoutStepTys inv (.named id ts cs))
    exact ⟨n+1, (pair_named ..).trans (node_agree h agree)⟩

/-! ## Substituting only type arguments

Const arguments in a field have already been substituted. Repeating that
substitution could fold a literal operation that was supplied as an argument.
-/
private def fill (σ : List Ty) : Ty → Ty
  | .named d ts cs => .named d (ts.map (fill σ)) cs
  | .param i => σ.getD i (.param i)
  | .run b t => .run b (fill σ t)
  | t => t

private theorem fill_nil (t : Ty) : fill [] t = t := by
  induction t using tyInduction with
  | named d ts cs ih =>
    rw [fill, List.map_congr_left (g := id) (fun x hx => ih x hx), List.map_id]
  | run b t ih => rw [fill, ih]
  | param => simp [fill, List.getD_eq_getElem?_getD]
  | _ => simp [fill]

private theorem fill_subst (σ ts : List Ty) (cs : List CArg) (t : Ty)
    (scope : ∀ j ∈ t.paramsIn, j < ts.length) :
    fill σ (t.subst ts cs) = t.subst (ts.map (fill σ)) cs := by
  induction t using tyInduction with
  | named d us ds ih =>
    have sub : ∀ u ∈ us, ∀ j ∈ u.paramsIn, j < ts.length := by
      intro u hu j hj
      apply scope
      have aux : Ty.paramsInList us = us.flatMap Ty.paramsIn := by
        clear ih scope hu
        induction us <;> simp [Ty.paramsInList, *]
      simp only [Ty.paramsIn, aux, List.mem_flatMap]
      exact ⟨u,hu,hj⟩
    simp only [Ty.subst, substList_eq_map, fill, List.map_map]
    exact congrArg (fun vs => Ty.named d vs (ds.map (CArg.subst cs)))
      (List.map_congr_left fun u hu => ih u hu (sub u hu))
  | param j =>
    have b := scope j (by simp [Ty.paramsIn])
    simp [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
  | run b t ih => rw [Ty.subst, fill, Ty.subst, ih scope]
  | _ => simp [Ty.subst, fill]

private def readsFields : LayoutCell → Bool
  | .fieldsInSequence | .tagThenPayloads => true
  | _ => false

private def repeats : LayoutCell → Bool
  | .elementsRepeated | .elementsRepeatedThenWord | .elementsRepeatedThenTwoWords => true
  | _ => false

private theorem steps (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg)
    {d : Decl} (hd : inv.find? id = some d) :
    layoutStepTys inv (.named id ts cs) =
      if readsFields (rowOf inv (.named id ts cs)).layout then
        d.allFields.map (fun f => f.ty.subst ts cs)
      else if repeats (rowOf inv (.named id ts cs)).layout then ts.take 1 else [] := by
  have ok := named_ok inv id ts cs
  unfold RowOK at ok
  rw [layoutStepTys.eq_def]
  simp only [ownedStepTys]
  cases e : (rowOf inv (.named id ts cs)).layout <;> rw [e] at ok <;> try rfl
  case fieldsInSequence =>
    change (rowOf inv (.named id ts cs)).parts = .fieldsOwned at ok
    rw [ok, partsStepTys]
    simp [declFieldTys, Inventory.declOf, hd, readsFields]
  case tagThenPayloads =>
    change (rowOf inv (.named id ts cs)).parts = .payloadFieldsOwned at ok
    rw [ok, partsStepTys]
    simp [declFieldTys, Inventory.declOf, hd, readsFields]

private theorem args_applied (inv : Inventory) (n : Nat) :
    ∀ u ∈ args n, Applied inv u := by
  simp [args, Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs]

private theorem generic (ar : Arity inv id ts cs) :
    Applied inv (.named id (args ts.length) cs) := by
  obtain ⟨d,hd,ht,hc⟩ := ar
  exact applied_named.mpr ⟨⟨d, hd, by simpa [args] using ht, hc⟩, args_applied _ _⟩

private theorem child_app (de : Declarations inv) (app : Applied inv (.named id ts cs))
    (h : u ∈ layoutStepTys inv (.named id ts cs)) : Applied inv u := by
  obtain ⟨⟨d,hd,_,_⟩,a⟩ := applied_named.mp app
  rw [steps _ _ _ _ hd] at h
  split at h
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact (de.2.2.2 id d (find_mem hd) f hf).1.subst a cs
  · split at h
    · exact a u (List.mem_of_mem_take h)
    · contradiction

private theorem fill_steps (de : Declarations inv) (σ : List Ty) (ar : Arity inv id ts cs) :
    layoutStepTys inv (.named id (ts.map (fill σ)) cs) =
      (layoutStepTys inv (.named id ts cs)).map (fill σ) := by
  obtain ⟨d,hd,n,_⟩ := ar
  rw [steps _ _ _ _ hd, steps inv id ts cs hd,
    Capabilities.row_length inv id _ ts (cs := cs) rfl]
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro f hf
    exact (fill_subst σ ts cs f.ty (n.symm ▸ (de.2.2.2 id d (find_mem hd) f hf).2.1)).symm
  · split <;> simp

private theorem fill_args (σ : List Ty) : (args σ.length).map (fill σ) = σ := by
  apply List.ext_getElem
  · simp [args]
  · intro i _ hi
    simp [args, fill, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem generic_steps (de : Declarations inv) (ar : Arity inv id ts cs) :
    layoutStepTys inv (.named id ts cs) =
      (layoutStepTys inv (.named id (args ts.length) cs)).map (fill ts) := by
  have h := fill_steps de ts (applied_named.mp (generic ar)).1
  rwa [fill_args] at h

private theorem node_fill (de : Declarations inv) (ar : Arity inv id ts cs) (σ : List Ty) :
    node inv id (ts.map (fill σ)) cs (raw inv) =
      node inv id (args ts.length) cs (fun t => raw inv (fill (ts.map (fill σ)) t)) := by
  have ar' : Arity inv id (ts.map (fill σ)) cs := by
    obtain ⟨d,hd,n,h⟩ := ar
    exact ⟨d,hd,by simpa using n,h⟩
  unfold node
  dsimp only
  rw [generic_steps de ar', List.length_map, Capabilities.row_length inv id _ (args ts.length)
    (cs := cs) rfl]
  have map (xs : List Ty) : (xs.map (fill (ts.map (fill σ)))).mapM (raw inv) =
      xs.mapM (fun t => raw inv (fill (ts.map (fill σ)) t)) := by
    induction xs <;> simp only [List.map_nil, List.map_cons, List.mapM_nil, List.mapM_cons, *]
  rw [map]

private abbrev R (inv : Inventory) := summaries layoutFollow inv

private def actuals (inv : Inventory) (n : Nat) (env : List (Option Pair))
    (id : DeclId) (ts : List Ty) (cs : List CArg) :=
  (List.range ts.length).map fun j =>
    if ((R inv).get (id,capOf cs)).needs.contains j then
      layoutIn inv (R inv) n env (ts.getD j .unit)
    else none

private theorem scoped_node (inv : Inventory) (n : Nat) (env : List (Option Pair))
    (id : DeclId) (ts : List Ty) (cs : List CArg) :
    layoutIn inv (R inv) (n+1) env (.named id ts cs) =
      node inv id (args ts.length) cs
        (layoutIn inv (R inv) n (actuals inv n env id ts cs)) := by
  rw [layoutIn, node_eq]
  have e : (args ts.length).head? = ts.head?.map (fun _ => Ty.param 0) := by
    cases ts <;> simp [args, List.range_succ_eq_map]
  rw [e]
  rfl

private theorem actual_get (inv : Inventory) (n : Nat) (env : List (Option Pair))
    (d : DeclId) (ts : List Ty) (cs : List CArg) (i : Nat) (lt : i < ts.length) :
    (actuals inv n env d ts cs).getD i none =
      if i ∈ ((R inv).get (d,capOf cs)).needs then layoutIn inv (R inv) n env ts[i] else none := by
  have h : i < (List.range ts.length).length := by simpa using lt
  simp [actuals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem lt]

private theorem sound (de : Declarations inv) (n : Nat) (σ : List Ty)
    (env : List (Option Pair))
    (good : ∀ i p, env.getD i none = some p → raw inv (σ.getD i (.param i)) = some p)
    (app : Applied inv t) (h : layoutIn inv (R inv) n env t = some p) :
    raw inv (fill σ t) = some p := by
  induction n generalizing t p σ env with
  | zero => cases h
  | succ n ih =>
    cases t with
    | param j => rw [fill]; exact good j p h
    | named d ts cs =>
      obtain ⟨ar, a⟩ := applied_named.mp app
      rw [scoped_node] at h
      rw [fill, raw_node, node_fill de ar]
      apply node_agree h
      intro u hu q e
      refine ih _ _ ?_ (child_app de (generic ar) hu) e
      intro i b hb
      by_cases lt : i < ts.length
      · rw [actual_get _ _ _ _ _ _ _ lt] at hb
        split at hb
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
            Option.map_some, Option.getD_some]
          exact ih σ env good (a _ (List.getElem_mem lt)) hb
        · contradiction
      · have le : (actuals inv n env d ts cs).length ≤ i := by simpa [actuals] using Nat.le_of_not_gt lt
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none le] at hb
    | run b t => cases b <;> cases h
    | _ => simp only [fill]; exact raw_iff.mpr ⟨1, h⟩

/-! ## A finite measure for scoped evaluation

Short n t excludes a path of n layout steps from t. For the scope
count we only need which const argument lists are present, never the
values of their entries.
-/

private def Short (inv : Inventory) : Nat → Ty → Prop
  | 0, _ => False
  | n + 1, t => ∀ u ∈ layoutStepTys inv t, Short inv n u

private theorem leaf_steps (inv : Inventory) (t : Ty) (h : ∀ d ts cs, t ≠ .named d ts cs) :
    layoutStepTys inv t = [] := by
  cases t with
  | named => exact (h _ _ _ rfl).elim
  | _ =>
    unfold layoutStepTys
    generalize (rowOf inv _).layout = c
    cases c <;> rfl

private theorem short_pair (h : layoutPair inv n t = some p) : Short inv n t := by
  induction n generalizing t p with
  | zero => cases h
  | succ n ih =>
    rw [Short]
    cases t with
    | named d ts cs =>
      rw [pair_named] at h
      intro u hu
      obtain ⟨q,hq⟩ := node_reads h u hu
      exact ih hq
    | _ => rw [leaf_steps _ _ (by simp)]; simp

private theorem longer (h : Short inv n t) {m : Nat} (le : n ≤ m) : Short inv m t := by
  induction n generalizing m t with
  | zero => exact False.elim h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact fun u hu => ih (h u hu) (by omega)

private theorem short_fill (de : Declarations inv) (app : Applied inv t) (σ : List Ty)
    (h : Short inv n (fill σ t)) : Short inv n t := by
  induction n generalizing t with
  | zero => exact False.elim h
  | succ n ih =>
    rw [Short] at h ⊢
    cases t with
    | named d ts cs =>
      rw [fill, fill_steps de σ (applied_named.mp app).1] at h
      exact fun u hu => ih (child_app de app hu) (h _ (List.mem_map.mpr ⟨u,hu,rfl⟩))
    | _ => rw [leaf_steps _ _ (by simp)]; simp

private def shape : Ty → Ty
  | .named d ts cs => .named d (ts.map shape) (List.replicate cs.length (.lit 0))
  | .run b t => .run b (shape t)
  | t => t

private theorem shape_subst (ts us : List Ty) (cs ds : List CArg) (t : Ty)
    (eq : ts.map shape = us.map shape) : shape (t.subst ts cs) = shape (t.subst us ds) := by
  induction t using tyInduction with
  | named d vs es ih =>
    simp only [Ty.subst, substList_eq_map, shape, List.map_map, List.length_map]
    exact congrArg (fun xs => Ty.named d xs (List.replicate es.length (.lit 0)))
      (List.map_congr_left fun v hv => ih v hv)
  | param j =>
    have h := congrArg (fun xs : List Ty => xs.getD j (.param j)) eq
    simp only [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_map] at *
    cases a : ts[j]? <;> cases b : us[j]? <;> simp [a,b,shape] at h ⊢ <;> exact h
  | run b e ih =>
    simp only [Ty.subst, shape]
    exact congrArg (Ty.run b) ih
  | _ => rfl

private theorem shape_steps (inv : Inventory) {d : Decl} (hd : inv.find? id = some d)
    {us : List Ty} {ds : List CArg} (eq : ts.map shape = us.map shape)
    (len : cs.length = ds.length) :
    (layoutStepTys inv (.named id ts cs)).map shape =
      (layoutStepTys inv (.named id us ds)).map shape := by
  rw [steps _ _ _ _ hd, steps _ _ _ _ hd, Capabilities.row_length inv id ts us len]
  split
  · rw [List.map_map, List.map_map]
    exact List.map_congr_left fun f _ => shape_subst ts us cs ds f.ty eq
  · split
    · simpa using congrArg (List.take 1) eq
    · rfl

private theorem short_shape (de : Declarations inv) (app : Applied inv u)
    (eq : shape t = shape u) (h : Short inv n t) : Short inv n u := by
  induction n generalizing t u with
  | zero => exact False.elim h
  | succ n ih =>
    rw [Short] at h ⊢
    cases u with
    | named d us ds =>
      obtain ⟨decl, hd, _⟩ := (applied_named.mp app).1
      cases t <;> simp only [shape, Ty.named.injEq, reduceCtorEq] at eq <;> try contradiction
      rename_i i ts cs
      obtain ⟨rfl, argsEq, csEq⟩ := eq
      have len : cs.length = ds.length := by simpa using congrArg List.length csEq
      intro v hv
      have m := List.mem_map_of_mem (f := shape) hv
      rw [← shape_steps inv hd argsEq len] at m
      obtain ⟨w,hw,ew⟩ := List.mem_map.mp m
      exact ih (child_app de app hv) ew (h w hw)
    | _ => rw [leaf_steps _ _ (by simp)]; simp

private abbrev Key := DeclId × Cap

private noncomputable def count (inv : Inventory) (n : Nat) (ks : List Key) : Nat := by
  classical
  exact (ks.filter fun k => decide (Short inv n (keyTy inv k))).length

private theorem count_le (inv : Inventory) (n : Nat) (ks : List Key) :
    count inv n ks ≤ ks.length := by
  unfold count
  exact List.length_filter_le ..

private theorem count_mono {m : Nat} (le : m ≤ n) (ks : List Key) :
    count inv m ks ≤ count inv n ks := by
  classical
  unfold count
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    by_cases small : Short inv m (keyTy inv k)
    · simp [small, longer small le, ih]
    · by_cases big : Short inv n (keyTy inv k) <;> simp [small, big] <;> omega

private theorem count_lt {m : Nat} (le : m ≤ n) {k : Key} {ks : List Key}
    (mem : k ∈ ks) (small : ¬ Short inv m (keyTy inv k)) (big : Short inv n (keyTy inv k)) :
    count inv m ks < count inv n ks := by
  classical
  induction ks with
  | nil => contradiction
  | cons i ks ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · have e := count_mono (inv := inv) le ks
      unfold count at *
      simp [small, big]
      omega
    · have e := ih h
      unfold count at *
      by_cases a : Short inv m (keyTy inv i)
      · simp [a, longer a le, e]
      · by_cases b : Short inv n (keyTy inv i) <;> simp [a, b] <;> omega

private theorem least (h : Short inv n t) :
    ∃ m, m < n ∧ Short inv (m+1) t ∧ ¬ Short inv m t := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    by_cases a : Short inv n t
    · obtain ⟨m,lt,b,c⟩ := ih a
      exact ⟨m,by omega,b,c⟩
    · exact ⟨n, Nat.lt_succ_self _, h, a⟩

private theorem body_short (de : Declarations inv) (ar : Arity inv id ts cs)
    (h : Short inv n (.named id ts cs)) :
    ∃ m, count inv m (keys inv) < count inv n (keys inv) ∧
      Short inv (m+1) (.named id (args ts.length) cs) := by
  let k := (id,capOf cs)
  have gen := generic ar
  have ge : Short inv n (.named id (args ts.length) cs) := by
    apply short_fill de gen ts
    rwa [fill, fill_args]
  have key := Capabilities.key_of_arity ar
  obtain ⟨d,hd,ht,hc⟩ := ar
  have eq : keyTy inv k = .named id (args ts.length) (capArgs (capOf cs)) := by
    simp [k, keyTy, args, hd, ht]
  have app : Applied inv (keyTy inv k) := by
    rw [eq]
    apply applied_named.mpr
    refine ⟨⟨d,hd,by simpa [args] using ht,?_⟩,args_applied _ _⟩
    rcases hc with hc | ⟨rfl,r⟩
    · exact .inl ((Capabilities.rep_length cs).trans hc)
    · exact .inr ⟨rfl,r⟩
  have sh : shape (keyTy inv k) = shape (.named id (args ts.length) cs) := by
    rw [eq, shape, shape, Capabilities.rep_length]
  have big := short_shape de app sh.symm ge
  obtain ⟨m,lt,b,c⟩ := least big
  exact ⟨m, count_lt (Nat.le_of_lt lt) key c big, short_shape de gen sh b⟩

private theorem trans {v : Ty} (path : Reach (layoutStepTys inv) t u)
    (rest : Reach (layoutStepTys inv) u v) : Reach (layoutStepTys inv) t v := by
  induction path with
  | refl => exact rest
  | step _ _ _ h _ ih => exact .step _ _ _ h (ih rest)

private theorem exit_path (de : Declarations inv) (app : Applied inv t) (σ : List Ty)
    (path : Reach (layoutStepTys inv) t u) :
    Reach (layoutStepTys inv) (fill σ t) (fill σ u) := by
  induction path with
  | refl => exact .refl _
  | step t v u edge _ ih =>
    cases t with
    | named d ts cs =>
      refine .step _ (fill σ v) _ ?_ (ih (child_app de app edge))
      rw [fill, fill_steps de σ (applied_named.mp app).1]
      exact List.mem_map.mpr ⟨v,edge,rfl⟩
    | _ => rw [leaf_steps _ _ (by simp)] at edge; contradiction

private theorem short_along (h : Short inv n t) (path : Reach (layoutStepTys inv) t u) :
    Short inv n u := by
  induction path with
  | refl => exact h
  | step t v u edge _ ih =>
    apply ih
    cases n with
    | zero => exact False.elim h
    | succ n => exact longer (h v edge) (Nat.le_succ n)

private theorem arg_depth {xs : List Ty} (h : t ∈ xs) : t.depth ≤ Ty.depthList xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [Ty.depthList]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

private theorem subst_depth (t : Ty) (k : Nat) (cs : List CArg) :
    (t.subst (args k) cs).depth = t.depth := by
  induction t using tyInduction with
  | named d ts ds ih =>
    simp only [Ty.subst, substList_eq_map, Ty.depth]
    congr 1
    induction ts with
    | nil => rfl
    | cons t ts rest =>
      rw [List.map_cons, Ty.depthList, Ty.depthList, ih t (by simp),
        rest (fun u hu => ih u (by simp [hu]))]
  | param j =>
    have get : (args k).getD j (.param j) = .param j := by
      by_cases lt : j < k
      · have b : j < (List.range k).length := by simpa using lt
        simp [args, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]
      · have b : (args k).length ≤ j := by simpa [args] using Nat.le_of_not_gt lt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none b, Option.getD_none]
    rw [Ty.subst, get]
  | run b t ih => simp only [Ty.subst, Ty.depth, ih]
  | _ => rfl

private theorem fold_bound {α : Type} (f : Nat → α → Nat)
    (inc : ∀ m x, m ≤ f m x) (xs : List α) (n : Nat) :
    n ≤ xs.foldl f n ∧ ∀ x ∈ xs, ∃ m, f m x ≤ xs.foldl f n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,g⟩ := ih (f n x)
    exact ⟨Nat.le_trans (inc n x) h, List.forall_mem_cons.mpr ⟨⟨n,h⟩,g⟩⟩

private theorem field_depth {d : Decl} {f : Field} (hd : inv.find? id = some d)
    (hf : f ∈ d.allFields) : f.ty.depth ≤ inv.fieldDepth := by
  let add := fun m (g : Field) => max m g.ty.depth
  have inc : ∀ m g, m ≤ add m g := fun _ _ => Nat.le_max_left ..
  let fields := fun m (x : DeclId × Decl) => x.2.allFields.foldl add m
  have up : ∀ m x, m ≤ fields m x := fun m x => (fold_bound add inc x.2.allFields m).1
  obtain ⟨m,h⟩ := (fold_bound fields up inv.decls 0).2 _ (find_mem hd)
  obtain ⟨k,e⟩ := (fold_bound add inc d.allFields m).2 f hf
  exact Nat.le_trans (Nat.le_max_right k _) (Nat.le_trans e h)

private theorem child_depth (ar : Arity inv id ts cs)
    (h : u ∈ layoutStepTys inv (.named id (args ts.length) cs)) :
    u.depth ≤ max inv.fieldDepth 2 := by
  obtain ⟨d,hd,_⟩ := ar
  rw [steps _ _ _ _ hd] at h
  split at h
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    rw [subst_depth]
    exact Nat.le_trans (field_depth hd hf) (Nat.le_max_left ..)
  · split at h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take h)
      simp only [Ty.depth]
      omega
    · contradiction

/-- A scope need only supply a parameter reached from the expression. -/
private def Provides (inv : Inventory) (σ : List Ty) (env : List (Option Pair)) (t : Ty) : Prop :=
  ∀ j, Reach (layoutStepTys inv) t (.param j) → ∀ q,
    raw inv (σ.getD j (.param j)) = some q → env.getD j none = some q

private theorem complete (de : Declarations inv) (D : Nat) (wide : max inv.fieldDepth 2 < D)
    (fuel : Nat) (σ : List Ty) (env : List (Option Pair))
    (good : Provides inv σ env t) (app : Applied inv t) (short : Short inv n t)
    (fits : count inv n (keys inv) * D + t.depth ≤ fuel)
    (h : raw inv (fill σ t) = some p) :
    layoutIn inv (R inv) fuel env t = some p := by
  induction fuel generalizing n σ env t p with
  | zero => cases t <;> simp only [Ty.depth] at fits <;> omega
  | succ fuel ih =>
    cases t with
    | param j =>
      rw [fill] at h
      exact good j (.refl _) p h
    | named d ts cs =>
      have ar := (applied_named.mp app).1
      obtain ⟨m,lt,body⟩ := body_short de ar short
      rw [fill, raw_node, node_fill de ar] at h
      rw [scoped_node]
      apply node_agree h
      intro v hv q e
      refine ih (n := m) _ _ ?_ (child_app de (generic ar) hv) (body v hv) ?_ e
      · intro j path a ha
        have fromHead := Reach.step _ v _ hv path
        obtain ⟨b,need⟩ := Capabilities.layout_needs summaryFixedPoint de app fromHead
        have reach := exit_path de (generic ar) ts fromHead
        rw [fill, fill_args, fill] at reach
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b, Option.getD_some] at reach
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem b,
          Option.map_some, Option.getD_some] at ha
        rw [actual_get _ _ _ _ _ _ _ b, ite_eq_left need]
        refine ih (n := n) σ env (fun i r => good i (trans reach r))
          ((applied_named.mp app).2 _ (List.getElem_mem b)) (short_along short reach) ?_ ha
        have := arg_depth (List.getElem_mem b)
        rw [Ty.depth] at fits
        omega
      · have prod := Nat.mul_le_mul_right D lt
        rw [Nat.succ_mul] at prod
        have := child_depth ar hv
        omega
    | run b t =>
      obtain ⟨_ | k, hk⟩ := raw_iff.mp h
      · cases hk
      rw [fill] at hk
      cases b <;> cases hk
    | _ =>
      obtain ⟨_ | k, hk⟩ := raw_iff.mp h
      · cases hk
      simp only [fill] at hk
      exact hk

private theorem decide_layout (de : Declarations inv) (app : Applied inv t) :
    layoutOf inv t = some p ↔ HasLayout inv t p := by
  let D := max t.depth (max inv.fieldDepth 2) + 2
  let fuel := ((keys inv).length + 1) * D
  change layoutIn inv (R inv) fuel [] t = some p ↔ _
  constructor
  · intro h
    have e := sound de fuel [] [] (by simp [List.getD_eq_getElem?_getD]) app h
    rw [fill_nil] at e
    exact raw_iff.mp e
  · rintro ⟨n,hn⟩
    refine complete de D (by unfold D; omega) fuel [] [] ?_ app (short_pair hn) ?_ ?_
    · intro i _ q h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none] at h
      obtain ⟨_ | k,hk⟩ := raw_iff.mp h <;> cases hk
    · have le := Nat.mul_le_mul_right D (count_le inv n (keys inv))
      unfold fuel
      rw [Nat.succ_mul]
      have : t.depth ≤ D := by unfold D; omega
      omega
    · rw [fill_nil]
      exact raw_iff.mpr ⟨n,hn⟩

end LayoutProof

theorem layoutDecides : LayoutDecides :=
  ⟨fun _ reg _ _ app => LayoutProof.decide_layout reg.1 app, LayoutProof.repeated⟩


namespace LayoutProof

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg}
  {t u root : Ty}

/-! ## Existence on acyclic storage demands -/

private theorem inline_form
    (h : repeats (rowOf inv (.named id ts cs)).layout = true) :
    (id = .prelude "Array" ∨ id = .prelude "Slots" ∨ id = .prelude "Ring") ∧ cs ≠ [] := by
  rw [rowOf] at h
  cases hr : namedRow id cs with
  | none =>
    rw [hr] at h
    cases hd : inv.find? id with
    | none => rw [hd] at h; contradiction
    | some d =>
      rw [hd] at h
      dsimp only at h
      unfold classRow at h
      split at h <;> repeat' first | contradiction | split at h
  | some r =>
    rw [hr] at h
    unfold namedRow at hr
    split at hr <;> (try split at hr) <;> cases hr <;> try contradiction
    all_goals constructor
    all_goals first | assumption | simp

private theorem inline_args (de : Declarations inv) (con : Concrete inv (.named id ts cs))
    (h : repeats (rowOf inv (.named id ts cs)).layout = true) :
    ∃ x k, ts = [x] ∧ cs = [.lit k] := by
  obtain ⟨ids, ne⟩ := inline_form h
  obtain ⟨d,hd,ht,hc⟩ := (applied_named.mp con.1).1
  have shape : (inv.find? id).map (fun d => (d.tparams.length, d.cparams)) = some (1,1) := by
    obtain ⟨_,e⟩ := de.1
    unfold Inventory.find?
    rw [e]
    rcases ids with rfl | rfl | rfl <;> rfl
  rw [hd] at shape
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj shape)
  have ht' := ht.trans a
  have hc' := (hc.resolve_right (fun f => ne f.1)).trans b
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp ht'
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hc'
  obtain ⟨k,rfl⟩ := con.2.2.2 id [x] [c] (by simp [Ty.withArgs]) c (by simp)
  exact ⟨x,k,rfl,rfl⟩

private theorem collect_pairs (xs : List Ty) (h : ∀ u ∈ xs, ∃ q, raw inv u = some q) :
    ∃ ps, xs.mapM (raw inv) = some ps ∧ ps.length = xs.length := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨q,hq⟩,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨ps,hp,hl⟩ := ih hs
    exact ⟨q::ps, by rw [List.mapM_cons,hq,hp]; rfl, by simp [hl]⟩

private theorem assemble_ok (de : Declarations inv) (con : Concrete inv (.named id ts cs))
    {ps : List Pair} (len : ps.length = (layoutStepTys inv (.named id ts cs)).length) :
    ∃ p, assemble (rowOf inv (.named id ts cs)).layout (inv.find? id) cs ps = some p := by
  obtain ⟨d,hd,_⟩ := (applied_named.mp con.1).1
  have ok := named_ok inv id ts cs
  have rep (r : repeats (rowOf inv (.named id ts cs)).layout = true) :
      ∃ k q, cs = [.lit k] ∧ ps = [q] := by
    obtain ⟨x,k,rfl,rfl⟩ := inline_args de con r
    rw [steps _ _ _ _ hd, ite_eq_right (by
      generalize (rowOf inv _).layout = c at r ⊢
      cases c <;> first | contradiction | decide), ite_eq_left r] at len
    obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp len
    exact ⟨k,q,rfl,hq⟩
  rw [hd]
  unfold RowOK at ok
  cases e : (rowOf inv (.named id ts cs)).layout <;> rw [e] at ok rep
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  all_goals first
    | exact False.elim ok
    | (obtain ⟨k,q,rfl,rfl⟩ := rep rfl; exact ⟨_,rfl⟩)

private theorem exists_step (de : Declarations inv) (con : Concrete inv t)
    (child : ∀ u ∈ layoutStepTys inv t, ∃ q, raw inv u = some q) :
    ∃ p, raw inv t = some p := by
  cases t with
  | named d ts cs =>
    obtain ⟨ps, hp, len⟩ := collect_pairs _ child
    obtain ⟨p,h⟩ := assemble_ok de con len
    exact ⟨p,raw_node.mpr (Option.bind_eq_some_iff.mpr ⟨ps,hp,h⟩)⟩
  | param j => exact (Nat.not_lt_zero _ (con.2.1.1 j (by simp [Ty.paramsIn]))).elim
  | run b e => exact (con.2.2.1 b e (by simp [Ty.withArgs])).elim
  | unit => exact ⟨(1,1),raw_iff.mpr ⟨1,rfl⟩⟩
  | int b s =>
    suffices ∃ p, (rowOf inv (.int b s)).layout.pair? = some p by
      obtain ⟨p,h⟩ := this
      exact ⟨p,raw_iff.mpr ⟨1,h⟩⟩
    unfold rowOf
    split <;> first | contradiction | exact ⟨_,rfl⟩
  | float b =>
    suffices ∃ p, (rowOf inv (.float b)).layout.pair? = some p by
      obtain ⟨p,h⟩ := this
      exact ⟨p,raw_iff.mpr ⟨1,h⟩⟩
    unfold rowOf
    split <;> first | contradiction | exact ⟨_,rfl⟩

private theorem edge_info (e : u ∈ layoutStepTys inv t) :
    u ∈ ownedStepTys inv t ∧ ∃ name, (u,name) ∈ layoutFieldSteps inv t := by
  cases t with
  | named d ts cs =>
    have ok := named_ok inv d ts cs
    unfold RowOK at ok
    have project (h : u ∈ declFieldTys inv (.named d ts cs) ts cs) :
        ∃ name : Option String, (u,name) ∈ (match inv.declOf (.named d ts cs) with
          | some decl => decl.allFields.map fun (f : Field) => (f.ty.subst ts cs, some f.name)
          | none => []) := by
      unfold declFieldTys at h
      cases hd : inv.declOf (.named d ts cs) <;> rw [hd] at h
      · contradiction
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
        exact ⟨some f.name,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
    rw [layoutFieldSteps.eq_def]
    rw [layoutStepTys.eq_def] at e
    cases c : (rowOf inv (.named d ts cs)).layout <;> rw [c] at e ok <;> try contradiction
    · refine ⟨e,project ?_⟩
      rw [ownedStepTys, show (rowOf inv (.named d ts cs)).parts = .fieldsOwned from ok] at e
      exact e
    · refine ⟨e,project ?_⟩
      rw [ownedStepTys, show (rowOf inv (.named d ts cs)).parts = .payloadFieldsOwned from ok] at e
      exact e
    all_goals
      constructor
      · rw [ownedStepTys, show (rowOf inv (.named d ts cs)).parts = .elementsOwned from ok]
        exact e
      · exact ⟨none, List.mem_map.mpr ⟨u,by rw [layoutStepTys.eq_def,c]; exact e,rfl⟩⟩
  | _ => rw [leaf_steps _ _ (by simp)] at e; contradiction

private theorem same (t : Ty) : (t == t) = true := by
  change Ty.beq t t = true
  induction t using tyInduction with
  | named d ts cs ih =>
    have ys : Ty.beqList ts ts = true := by
      induction ts with
      | nil => rfl
      | cons x xs rest =>
        simp [Ty.beqList, ih x (by simp), rest (fun u hu => ih u (by simp [hu]))]
    simp [Ty.beq, ys]
  | run b t ih => simp [Ty.beq, ih]
  | _ => simp [Ty.beq]

/-- For every ancestor, a return found from here also witnesses a
cycle starting at that ancestor. The paths include the current node. -/
private def Trails (inv : Inventory) (seen : List Ty) (t : Ty) : Prop :=
  ∀ x ∈ t :: seen, ∃ path : List (Ty × Option String),
    (∀ v ∈ path, v.1 ∈ t :: seen) ∧
    ∀ n, layoutCycles inv x n path t ≠ [] → LayoutCycle inv x

private theorem here (inv : Inventory) (seen : List Ty) (t : Ty) :
    ∃ path : List (Ty × Option String), (∀ v ∈ path, v.1 ∈ t :: seen) ∧
      ∀ n, layoutCycles inv t n path t ≠ [] → LayoutCycle inv t :=
  ⟨[], by simp, fun n h => ⟨n,h⟩⟩

private theorem extend {seen : List Ty} (tr : Trails inv seen t)
    (e : u ∈ layoutStepTys inv t) (no : ¬ LayoutCycle inv u) :
    u ∉ t :: seen ∧ Trails inv (t :: seen) u := by
  obtain ⟨name,edge⟩ := (edge_info e).2
  have fresh : u ∉ t :: seen := by
    intro hu
    obtain ⟨path,_,back⟩ := tr u hu
    apply no
    apply back 1
    rw [layoutCycles]
    intro empty
    have h := List.flatMap_eq_nil_iff.mp empty _ edge
    simp [same] at h
  refine ⟨fresh, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact here ..
  obtain ⟨path,sub,back⟩ := tr x hx
  refine ⟨path ++ [(u,name)], ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_cons_of_mem _ (sub v hv)
    · obtain rfl := List.mem_singleton.mp hv
      simp
  · intro n hn
    apply back (n+1)
    rw [layoutCycles]
    intro empty
    have h := List.flatMap_eq_nil_iff.mp empty _ edge
    have ne : (u == x) ≠ true := fun eq => fresh (Capabilities.eq_ty _ _ eq ▸ hx)
    have notSeen : path.any (fun y => y.1 == u) ≠ true := by
      intro a
      obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp a
      exact fresh (Capabilities.eq_ty _ _ eq ▸ sub y hy)
    exact hn (by simpa only [ite_eq_right ne, ite_eq_right notSeen] using h)

private theorem exists_raw (de : Declarations inv) (stored : Stored inv root)
    (acyc : ¬ CyclicBelow inv root) (remaining seen : List Ty) (n : Nat)
    (length : remaining.length ≤ n)
    (cover : ∀ x, OwnedPart inv root x → x ∉ seen → x ∈ remaining)
    (reach : Reach (layoutStepTys inv) root t) (owned : OwnedPart inv root t)
    (fresh : t ∉ seen) (tr : Trails inv seen t) : ∃ p, raw inv t = some p := by
  induction n generalizing remaining seen t with
  | zero =>
    have mem := cover t owned fresh
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero length)
    rw [e] at mem
    contradiction
  | succ n ih =>
    apply exists_step de (stored.2 _ reach)
    intro u edge
    have ru := trans reach (.step t u u edge (.refl _))
    obtain ⟨next,tr'⟩ := extend tr edge (fun c => acyc ⟨u,ru,c⟩)
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (cover _ owned fresh)
    have ou : OwnedPart inv root u := by
      have join {x y : Ty} (r : OwnedPart inv x y) (s : u ∈ ownedStepTys inv y) :
          OwnedPart inv x u := by
        induction r with
        | refl => exact .step _ _ _ s (.refl _)
        | step _ _ _ h _ ind => exact .step _ _ _ h (ind s)
      exact join owned (edge_info edge).1
    refine ih (a ++ b) (t :: seen) ?_ ?_ ru ou next tr'
    · simp only [List.length_append, List.length_cons] at length ⊢
      omega
    · intro x ox notin
      simp only [List.mem_cons, not_or] at notin
      have mem := cover x ox notin.2
      simpa [notin.1] using mem

end LayoutProof

theorem layoutAcyclicWellFormed_of (finite : PartTypesFinite) : LayoutAcyclicWellFormed := by
  intro inv t reg stored no
  obtain ⟨xs,_,mem⟩ := finite inv t reg (stored.2 t (.refl _)).1
  have tr : LayoutProof.Trails inv [] t := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact LayoutProof.here ..
  obtain ⟨p,h⟩ := LayoutProof.exists_raw reg.1 stored no xs [] xs.length (Nat.le_refl _)
    (fun x o _ => (mem x).mpr o) (.refl _) (.refl _) (by simp) tr
  rw [(layoutDecides.1 inv reg t p (stored.2 t (.refl _)).1).mpr (LayoutProof.raw_iff.mp h)]
  rfl

end Kernel
