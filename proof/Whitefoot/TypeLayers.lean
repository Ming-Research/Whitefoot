module

public import Whitefoot.TypeArguments

/-! # Finite layers of substitutions

The generated-argument proof and the layout traversal both use a rank
on declaration identities, with a finite set of vectors at each rank.
These lemmas depend only on types and directed graphs. -/

@[expose] public section


namespace Kernel.L3

theorem find_mem {inv : Inventory} {id : DeclId} {d : Decl}
    (found : inv.find? id = some d) : (id, d) ∈ inv.decls := by
  unfold Inventory.find? at found
  obtain ⟨⟨i, decl⟩, get, rfl⟩ := Option.map_eq_some_iff.mp found
  have e : i = id := by simpa using List.find?_some get
  subst i
  exact List.mem_of_find?_eq_some get

inductive Walk {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Walk step x x
  | next (x y z : α) : step x y → Walk step y z → Walk step x z

private theorem inList {α : Type} {P : α → Prop} (a : α) (l : List α) (ha : P a)
    (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ ha) (hl _)

/-- Structural induction with one hypothesis per type argument and none for a
function argument. -/
theorem tyInduction {P : Ty → Prop}
    (int : ∀ b s, P (.int b s)) (float : ∀ b, P (.float b)) (unit : P .unit)
    (named : ∀ d ts cs fs, (∀ t ∈ ts, P t) → P (.named d ts cs fs))
    (param : ∀ j, P (.param j)) (run : ∀ b t, P t → P (.run b t)) (t : Ty) : P t :=
  @Ty.rec P (fun _ => True) (fun ts => ∀ x ∈ ts, P x) (fun _ => True) int float unit
    (fun d ts cs fs ih _ => named d ts cs fs ih) param run
    (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ h => nomatch h) (fun a l => inList a l)
    trivial (fun _ _ _ _ => trivial) t

/-- Structural induction over types and the function arguments inside them. -/
theorem tyFnInduction {P : Ty → Prop} {Q : FnTy → Prop}
    (int : ∀ b s, P (.int b s)) (float : ∀ b, P (.float b)) (unit : P .unit)
    (named : ∀ d ts cs fs, (∀ t ∈ ts, P t) → (∀ f ∈ fs, Q f) → P (.named d ts cs fs))
    (param : ∀ j, P (.param j)) (run : ∀ b t, P t → P (.run b t))
    (fnParam : ∀ j, Q (.param j))
    (fn : ∀ r ts cs fs, (∀ t ∈ ts, P t) → (∀ f ∈ fs, Q f) → Q (.fn r ts cs fs)) :
    (∀ t, P t) ∧ ∀ f, Q f :=
  ⟨fun t => @Ty.rec P Q (fun ts => ∀ x ∈ ts, P x) (fun fs => ∀ x ∈ fs, Q x) int float unit
      named param run fnParam fn (fun _ h => nomatch h) (fun a l => inList a l)
      (fun _ h => nomatch h) (fun a l => inList a l) t,
   fun f => @FnTy.rec P Q (fun ts => ∀ x ∈ ts, P x) (fun fs => ∀ x ∈ fs, Q x) int float unit
      named param run fnParam fn (fun _ h => nomatch h) (fun a l => inList a l)
      (fun _ h => nomatch h) (fun a l => inList a l) f⟩

theorem substList_eq_map (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (ts : List Ty) :
    Ty.substList σ ρ φ ts = ts.map (Ty.subst σ ρ φ) := by
  induction ts <;> simp [Ty.substList, *]

theorem fnSubstList_eq_map (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (fs : List FnTy) :
    FnTy.substList σ ρ φ fs = fs.map (FnTy.subst σ ρ φ) := by
  induction fs <;> simp [FnTy.substList, *]

theorem closedList_eq (ts : List Ty) : Ty.closedList ts = ts.all Ty.closed := by
  induction ts <;> simp [Ty.closedList, *]

theorem fnClosedList_eq (fs : List FnTy) : FnTy.closedList fs = fs.all FnTy.closed := by
  induction fs <;> simp [FnTy.closedList, *]

theorem withArgsList_eq (ts : List Ty) :
    Ty.withArgsList ts = ts.flatMap Ty.withArgs := by
  induction ts <;> simp [Ty.withArgsList, *]

namespace GeneratedProof

section Lists
variable {α : Type}

def listsUpTo (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: l.flatMap fun a => (listsUpTo l n).map (a :: ·)

theorem mem_listsUpTo {l xs : List α} {n : Nat} (hlen : xs.length ≤ n)
    (hmem : ∀ x ∈ xs, x ∈ l) : xs ∈ listsUpTo l n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [listsUpTo]
    | cons a xs => simp at hlen
  | succ n ih =>
    cases xs with
    | nil => simp [listsUpTo]
    | cons a xs =>
      have ht := ih (xs := xs) (Nat.le_of_succ_le_succ hlen)
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      rw [listsUpTo]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a, hmem a (by simp), List.mem_map.mpr ⟨xs, ht, rfl⟩⟩)

end Lists

theorem const_closed (ρ : List CArg) (c : CArg) (hc : c.closed = true) :
    c.subst ρ = c.subst [] := by
  induction c with
  | lit | named => rfl
  | param => cases hc
  | op o a b iha ihb =>
    rw [CArg.closed, Bool.and_eq_true] at hc
    rw [CArg.subst, CArg.subst, iha hc.1, ihb hc.2]

/-! ## Rank in the written graph -/

section Rank

variable {α : Type} {edge : α → α → Prop} {x y z : α}

theorem joinWalk (h : Walk edge x y) (g : Walk edge y z) : Walk edge x z := by
  induction h with
  | refl => exact g
  | next x y _ h _ ih => exact .next x y z h (ih g)

def Before (edge : α → α → Prop) (z x : α) : Prop :=
  Walk edge z x ∧ ¬ Walk edge x z

theorem before_mono (h : Walk edge x y) (hz : Before edge z x) : Before edge z y :=
  ⟨joinWalk hz.1 h, fun g => hz.2 (joinWalk h g)⟩

open Classical in
noncomputable def earlier (edge : α → α → Prop) (x z : α) : Bool :=
  decide (Before edge z x)

theorem earlier_iff : earlier edge x z = true ↔ Before edge z x := by
  simp [earlier]

noncomputable def rank (edge : α → α → Prop) (l : List α) (x : α) : Nat :=
  l.countP (earlier edge x)

theorem rank_le (edge : α → α → Prop) (l : List α) (x : α) : rank edge l x ≤ l.length :=
  List.countP_le_length

theorem rank_eq (l : List α) (h : Walk edge x y) (g : Walk edge y x) :
    rank edge l x = rank edge l y := by
  have he : earlier edge x = earlier edge y := by
    funext z
    by_cases hz : Before edge z x
    · exact (earlier_iff.mpr hz).trans (earlier_iff.mpr (before_mono h hz)).symm
    · have hx : earlier edge x z = false := Bool.eq_false_iff.mpr (fun e => hz (earlier_iff.mp e))
      have hy : earlier edge y z = false :=
        Bool.eq_false_iff.mpr (fun e => hz (before_mono g (earlier_iff.mp e)))
      exact hx.trans hy.symm
  unfold rank
  rw [he]

theorem count_mono {f g : α → Bool} (h : ∀ z, f z = true → g z = true) (l : List α) :
    l.countP f ≤ l.countP g := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases hf : f z = true
    · simp only [ite_eq_left hf, ite_eq_left (h z hf)]
      omega
    · simp only [ite_eq_right hf]
      split <;> omega

theorem count_strict {f g : α → Bool} (h : ∀ z, f z = true → g z = true)
    {l : List α} (hx : x ∈ l) (hf : f x ≠ true) (hg : g x = true) :
    l.countP f < l.countP g := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · have hle := count_mono h l
      simp only [ite_eq_right hf, ite_eq_left hg]
      omega
    · have hlt := ih hm
      by_cases hz : f z = true
      · simp only [ite_eq_left hz, ite_eq_left (h z hz)]
        omega
      · simp only [ite_eq_right hz]
        split <;> omega

theorem rank_lt {l : List α} (hx : x ∈ l) (h : Walk edge x y) (g : ¬ Walk edge y x) :
    rank edge l x < rank edge l y := by
  unfold rank
  refine count_strict ?_ hx ?_ (earlier_iff.mpr ⟨h, g⟩)
  · exact fun _ he => earlier_iff.mpr (before_mono h (earlier_iff.mp he))
  · exact fun he => (earlier_iff.mp he).2 (.refl x)

end Rank

end GeneratedProof

/-- No substitution changes a closed type or a closed function argument. -/
theorem closed_substs (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    (∀ t : Ty, t.closed = true → t.subst σ ρ φ = t.subst [] [] []) ∧
    ∀ f : FnTy, f.closed = true → f.subst σ ρ φ = f.subst [] [] [] := by
  apply tyFnInduction
  case int | float | unit => intros; rfl
  case param => intro _ h; simp [Ty.closed] at h
  case fnParam => intro _ h; simp [FnTy.closed] at h
  case run =>
    intro b t ih h
    rw [Ty.closed] at h
    rw [Ty.subst, Ty.subst, ih h]
  case named =>
    intro d ts cs fs iht ihf h
    simp only [Ty.closed, closedList_eq, fnClosedList_eq, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Ty.subst, substList_eq_map, fnSubstList_eq_map]
    rw [List.map_congr_left fun t ht => iht t ht (h.1.1 t ht),
      List.map_congr_left fun c hc => GeneratedProof.const_closed ρ c (h.1.2 c hc),
      List.map_congr_left fun f hf => ihf f hf (h.2 f hf)]
  case fn =>
    intro r ts cs fs iht ihf h
    simp only [FnTy.closed, closedList_eq, fnClosedList_eq, Bool.and_eq_true, List.all_eq_true] at h
    simp only [FnTy.subst, substList_eq_map, fnSubstList_eq_map]
    rw [List.map_congr_left fun t ht => iht t ht (h.1.1 t ht),
      List.map_congr_left fun c hc => GeneratedProof.const_closed ρ c (h.1.2 c hc),
      List.map_congr_left fun f hf => ihf f hf (h.2 f hf)]

mutual
theorem same_type (t : Ty) : t.beq t = true := by
  cases t with
  | named id ts cs fs => simp [Ty.beq, same_types ts, same_functions fs]
  | run p e => simp [Ty.beq, same_type e]
  | _ => simp [Ty.beq]

theorem same_types (ts : List Ty) : Ty.beqList ts ts = true := by
  cases ts with
  | nil => simp [Ty.beqList]
  | cons t ts => simp [Ty.beqList, same_type t, same_types ts]

theorem same_function (f : FnTy) : f.beq f = true := by
  cases f with
  | param => simp [FnTy.beq]
  | fn r ts cs fs => simp [FnTy.beq, same_types ts, same_functions fs]

theorem same_functions (fs : List FnTy) : FnTy.beqList fs fs = true := by
  cases fs with
  | nil => simp [FnTy.beqList]
  | cons f fs => simp [FnTy.beqList, same_function f, same_functions fs]
end

end Kernel.L3
