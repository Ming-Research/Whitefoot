import Whitefoot.TypeArguments

/-! # Finite layers of substitutions

The generated-argument proof and the layout traversal both use a rank
on declaration identities, with a finite set of vectors at each rank.
These lemmas depend only on types and directed graphs. -/

namespace Kernel

mutual
/-- A type and every type argument in it, at any depth. -/
def Ty.withArgs : Ty → List Ty
  | .named d ts cs => .named d ts cs :: Ty.withArgsList ts
  | .run p e => .run p e :: Ty.withArgs e
  | t => [t]

def Ty.withArgsList : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.withArgs t ++ Ty.withArgsList ts
end

namespace L3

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

/-- Structural induction with one hypothesis per type argument. -/
theorem tyInduction {P : Ty → Prop}
    (int : ∀ b s, P (.int b s)) (float : ∀ b, P (.float b)) (unit : P .unit)
    (named : ∀ d ts cs, (∀ t ∈ ts, P t) → P (.named d ts cs))
    (param : ∀ j, P (.param j)) (run : ∀ b t, P t → P (.run b t)) (t : Ty) : P t :=
  @Ty.rec P (fun ts => ∀ x ∈ ts, P x) int float unit named param run
    (fun _ h => nomatch h)
    (fun _ _ ih rest y h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ ih) (rest y)) t

theorem substList_eq_map (σ : List Ty) (ρ : List CArg) (ts : List Ty) :
    Ty.substList σ ρ ts = ts.map (Ty.subst σ ρ) := by
  induction ts <;> simp [Ty.substList, *]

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

mutual
theorem same_type (t : Ty) : t.beq t = true := by
  cases t with
  | named id ts cs => simp [Ty.beq, same_types ts]
  | run p e => simp [Ty.beq, same_type e]
  | _ => simp [Ty.beq]

theorem same_types (ts : List Ty) : Ty.beqList ts ts = true := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [Ty.beqList, same_type t, same_types ts]
end

end L3
end Kernel
