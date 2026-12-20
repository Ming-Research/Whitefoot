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
    exact ⟨fun h => if_pos h, fun h => if_neg (Nat.not_le_of_lt h)⟩
  · intro target block lengths
    constructor
    · intro n h
      unfold segmentsSize at h
      split at h
      · split at h
        · exact ⟨(SizeOutcome.size.inj h).symm, SizeOutcome.size.inj h ▸ ‹_ ≤ target›⟩
        · contradiction
      · contradiction
    · intro h
      unfold segmentsSize
      rw [if_neg (Nat.not_le_of_lt h)]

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
  rw [roundUp, if_neg (Nat.ne_of_gt ha), q, eq]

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
      simp only [exactRound _ _ ha h, max_self, ← Nat.succ_mul]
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
    unfold namedRow at h
    split at h <;> (try split at h) <;> cases h <;> unfold RowOK <;> decide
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
    split at h <;> cases h <;> unfold Aligned <;> decide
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
    cases (ownedStepTys inv (.named d ts cs)).mapM f <;> rfl
  | tagThenPayloads =>
    cases inv.find? d <;> cases ownedStepTys inv (.named d ts cs) with
    | nil => rfl
    | cons x xs =>
      simp only [List.mapM_cons]
      cases f x <;> cases xs.mapM f <;> rfl
  | elementsRepeated | elementsRepeatedThenWord | elementsRepeatedThenTwoWords =>
    cases ts with
    | nil => rfl
    | cons x xs =>
      simp only [List.take_succ_cons, List.take_zero, List.mapM_cons]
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
    exact ⟨fun e => nomatch e, fun hp => (h ⟨_,hp⟩).elim⟩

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
  | _ => rfl

private theorem fill_subst (σ ts : List Ty) (cs : List CArg) (t : Ty)
    (scope : ∀ j ∈ t.paramsIn, j < ts.length) :
    fill σ (t.subst ts cs) = t.subst (ts.map (fill σ)) cs := by
  induction t using tyInduction with
  | named d us ds ih =>
    have sub : ∀ u ∈ us, ∀ j ∈ u.paramsIn, j < ts.length := by
      intro u hu j hj
      apply scope
      have aux : Ty.paramsInList us = us.flatMap Ty.paramsIn := by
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
  | _ => rfl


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
  rw [layoutStepTys, ownedStepTys]
  cases e : (rowOf inv (.named id ts cs)).layout <;> rw [e] at ok <;> try rfl
  all_goals simp [ok, readsFields, partsStepTys, declFieldTys, Inventory.declOf, hd]

private theorem args_applied (inv : Inventory) (n : Nat) :
    ∀ u ∈ args n, Applied inv u := by
  simp [args, Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs]

private theorem generic (ar : Arity inv id ts cs) :
    Applied inv (.named id (args ts.length) cs) := by
  obtain ⟨d,hd,ht,hc⟩ := ar
  exact applied_named.mpr ⟨⟨d, hd, by simpa [args] using ht, hc⟩, args_applied ..⟩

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
  apply List.ext_getElem <;> simp [args, fill, List.getD_eq_getElem?_getD]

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
    induction xs <;> simp only [List.map_nil, List.map_cons, List.mapM_cons, *]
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

private theorem sound (de : Declarations inv) (n : Nat) (σ : List Ty)
    (env : List (Option Pair))
    (good : ∀ i p, env.getD i none = some p → raw inv (σ.getD i (.param i)) = some p)
    (app : Applied inv t) (h : layoutIn inv (R inv) n env t = some p) :
    raw inv (fill σ t) = some p := by
  induction n generalizing t p σ env with
  | zero => cases h
  | succ n ih =>
    cases t with
    | param j => exact good j p h
    | named d ts cs =>
      obtain ⟨ar, a⟩ := applied_named.mp app
      rw [scoped_node] at h
      rw [fill, raw_node, node_fill de ar]
      apply node_agree h
      intro u hu q e
      refine ih _ _ ?_ (child_app de (generic ar) hu) e
      intro i b hb
      by_cases lt : i < ts.length
      · simp [actuals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] at hb ⊢
        exact ih σ env good (a _ (List.getElem_mem lt)) hb.2
      · simp [actuals, List.getD_eq_getElem?_getD, Nat.le_of_not_gt lt] at hb
    | run b t => cases b <;> cases h
    | _ => exact raw_iff.mpr ⟨1, h⟩


end LayoutProof
end Kernel
