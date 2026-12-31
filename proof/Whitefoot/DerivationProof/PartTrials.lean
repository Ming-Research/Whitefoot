module

public import Whitefoot.DerivationProof.PartPairs
public import Whitefoot.DerivationProof.PartGains

/-! # Simulating trials of pairs and of the disequalities they supply -/

@[expose] public section


namespace Kernel.Der.Parts

open Order

def Supports (c : Ctx) (M ls : List Lit) : Prop := ∀ l ∈ ls, Backed c M l

def Safe (c : Ctx) (M : List Lit) (left : List (List Lit)) : Prop :=
  left ≠ [] ∧ ∀ w, left = [w] → Supports c M w

variable {c : Ctx} {M N ls w : List Lit} {cs : List (List Lit)}
  {low low' : List Lit → Bool}

theorem Supports.mono (h : Supports c M ls) (sub : M ⊆ N) : Supports c N ls :=
  fun l hl => (h l hl).mono sub

theorem Supports.append (h : Supports c M ls) (hw : Supports c M w) : Supports c M (ls ++ w) :=
  fun l hl => (List.mem_append.mp hl).elim (h l) (hw l)

theorem supports_sub (h : ls ⊆ M) : Supports c M ls := fun _ hl => .mem (h hl)

theorem Safe.of_mem (hm : w ∈ cs) (hs : Supports c M w) : Safe c M cs := by
  refine ⟨(fun h => by rw [h] at hm; cases hm), ?_⟩
  intro v he
  rw [he] at hm
  rwa [← List.mem_singleton.mp hm]

theorem Safe.more {xs : List (List Lit)} (h : Safe c M cs) (hf : Fewer cs xs) : Safe c M xs := by
  refine ⟨fun he => h.1 (List.eq_nil_of_length_eq_zero (by have := hf.len; rw [he] at this; exact Nat.le_zero.mp this)), ?_⟩
  intro w hw
  subst xs
  obtain ⟨hne, hk⟩ := h
  have hn := hf.len
  rcases cs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · exact (hne rfl).elim
  · rw [← List.mem_singleton.mp (hf.sub x List.mem_cons_self)]
    exact hk x rfl
  · simp at hn

/-- What a trial at the next lower level must preserve. -/
structure Trials (c : Ctx) (M ls : List Lit) (low low' : List Lit → Bool) : Prop where
  settled : Decide.Settled c true low' M
  gains : M ⊆ c.gains
  supply : Supply c
  openSet : low' M = false
  lift : ∀ w v, v ⊆ c.gains → Supports c (M ++ v) w →
    low (ls ++ w) = true → low' (M ++ v) = true

def leaves (low : List Lit → Bool) (ls : List Lit) (cs : List (List Lit)) :=
  cs.filter (fun w => !low (ls ++ w))

theorem Trials.forced (t : Trials c M ls low low') (hw : w ∈ cs) (hs : Supports c M w) :
    Safe c M (leaves low ls cs) := by
  apply Safe.of_mem (w := w) _ hs
  refine List.mem_filter.mpr ⟨hw, ?_⟩
  have h := t.lift w [] (List.nil_subset _) (by simpa using hs)
  rw [List.append_nil, t.openSet] at h
  cases he : low (ls ++ w) with
  | false => rfl
  | true => exact (Bool.false_ne_true (h he)).elim

theorem Trials.shared (t : Trials c M ls low low') (hi : cs ∈ c.items M)
    (hg : Offers c cs) : Safe c M (leaves low ls cs) := by
  have hsrc : Source.trial cs ∈ c.sources true M :=
    List.mem_append_right _ (List.mem_map.mpr ⟨cs, hi, rfl⟩)
  obtain ⟨hne, hk⟩ := t.settled.keeps hsrc
  have safe : Safe c M (leaves low' M cs) := by
    refine ⟨hne, ?_⟩
    intro w hw
    have hm : w ∈ leaves low' M cs := by rw [hw]; exact List.mem_cons_self
    exact supports_sub (fun _ h => hk w hw (fun _ m => hg w (List.mem_filter.mp hm).1 m) _ h)
  apply safe.more
  let p := fun w : List Lit => if w ∈ cs then !low (ls ++ w) else true
  have he : leaves low ls cs = cs.filter p := by
    apply List.filter_congr
    intro w hw
    simp [p, hw]
  rw [he]
  apply Fewer.filter
  intro w
  by_cases hw : w ∈ cs
  · simp only [p, hw, ↓reduceIte]
    exact not_mono (t.lift w w (hg w hw) (supports_sub (fun _ h => List.mem_append_right _ h)))
  · simp [p, hw]

def Corresponds (c : Ctx) (M : List Lit) (e g : Affine) :=
  Always c M fun _ s => s.apply e = s.apply g

private theorem corresponding {e g : Affine} (h : Corresponds c M e g)
    (sub : M ⊆ N) (hg : Lit.le g ∈ N) : Supports c N [.le e] := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  apply Backed.le
  intro L s m hs
  exact .le _ (.inr ⟨g, m (List.mem_append_right _ hg), Always.mono h sub m hs⟩)

private theorem binary (t : Trials c M ls low low') {a b g h : Affine}
    (ha : Corresponds c M a g) (hb : Corresponds c M b h)
    (hg : Lit.le g ∈ c.gains) (hh : Lit.le h ∈ c.gains)
    (hs : leaves low' M [[.le g], [.le h]] ≠ [])
    (hk : ∀ w, leaves low' M [[.le g], [.le h]] = [w] → w ⊆ M) :
    Safe c M (leaves low ls [[.le a], [.le b]]) := by
  have one : ∀ u v, Corresponds c M u v → Lit.le v ∈ c.gains →
      low' (M ++ [.le v]) = false → low (ls ++ [.le u]) = false := by
    intro u v hu hv h0
    have lift := t.lift [.le u] [.le v] (by simpa using hv)
      (corresponding hu (List.sublist_append_left _ _).subset (List.mem_append_right _ List.mem_cons_self))
    rw [h0] at lift
    cases he : low (ls ++ [.le u]) with
    | false => rfl
    | true => exact (Bool.false_ne_true (lift he)).elim
  cases h1 : low' (M ++ [.le g]) <;> cases h2 : low' (M ++ [.le h])
  · simp [leaves, one _ _ ha hg h1, one _ _ hb hh h2, Safe]
  · have hm := hk [.le g] (by simp [leaves, h1, h2])
    exact Safe.of_mem (w := [.le a]) (by simp [leaves, one _ _ ha hg h1])
      (corresponding ha (fun _ m => m) (hm List.mem_cons_self))
  · have hm := hk [.le h] (by simp [leaves, h1, h2])
    exact Safe.of_mem (w := [.le b]) (by simp [leaves, one _ _ hb hh h2])
      (corresponding hb (fun _ m => m) (hm List.mem_cons_self))
  · exact (hs (by simp [leaves, h1, h2])).elim

theorem Trials.literal (t : Trials c M ls low low') {l : Lit} (hl : Backed c M l)
    (hc : litCases l = some cs) : Safe c M (leaves low ls cs) := by
  cases hl with
  | mem h =>
    exact t.shared (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, h, hc⟩))
      (t.supply.lits _ (t.gains h) _ hc)
  | eq _ | le _ => cases hc
  | forced _ h =>
    cases hc
    rcases h with h | h
    · apply t.forced List.mem_cons_self
      intro _ hm
      obtain rfl := List.mem_singleton.mp hm
      exact .le h
    · apply t.forced (List.mem_cons_of_mem _ List.mem_cons_self)
      intro _ hm
      obtain rfl := List.mem_singleton.mp hm
      exact .le h
  | @twin e g _ hg h =>
    cases hc
    let ds := sides (.ne g)
    have hi : ds ∈ c.items M := List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hg, rfl⟩)
    have ho := t.supply.lits _ (t.gains hg) ds rfl
    have hh := t.settled.keeps (src := .trial ds)
      (List.mem_append_right _ (List.mem_map.mpr ⟨ds, hi, rfl⟩))
    have hs : leaves low' M ds ≠ [] := hh.1
    have hk : ∀ w, leaves low' M ds = [w] → w ⊆ M := by
      intro w hw l hl
      have hm : w ∈ leaves low' M ds := by rw [hw]; exact List.mem_cons_self
      exact hh.2 w hw (fun _ m => ho w (List.mem_filter.mp hm).1 m) l hl
    have h1 : Lit.le (g + 1) ∈ c.gains := ho _ List.mem_cons_self List.mem_cons_self
    have h2 : Lit.le (1 - g) ∈ c.gains := ho _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    rcases h with h | h
    · apply binary t _ _ h1 h2 hs hk
      · intro L s m hm
        exact (apply_eq_iff _ _ _).mpr fun u => by rw [apply_add, apply_add, h m hm]
      · intro L s m hm
        exact (apply_eq_iff _ _ _).mpr fun u => by rw [apply_eval_sub, apply_eval_sub, h m hm]
    · have rev : leaves low' M [[.le (1 - g)], [.le (g + 1)]] = (leaves low' M ds).reverse := by
        cases h1 : low' (M ++ [.le (g + 1)]) <;> cases h2 : low' (M ++ [.le (1 - g)]) <;>
          simp [leaves, ds, sides, h1, h2]
      have kr : ∀ w, leaves low' M [[.le (1 - g)], [.le (g + 1)]] = [w] → w ⊆ M := by
        intro w hw
        rw [rev] at hw
        apply hk
        simpa using congrArg List.reverse hw
      apply binary t _ _ h2 h1 _ kr
      · intro L s m hm
        apply (apply_eq_iff _ _ _).mpr
        intro u
        rw [apply_add, apply_eval_sub, h m hm, apply_eval_sub, Sol.eval_apply s 0, SolveProof.eval_zero]
        omega
      · intro L s m hm
        apply (apply_eq_iff _ _ _).mpr
        intro u
        rw [apply_eval_sub, apply_add, h m hm, apply_eval_sub, Sol.eval_apply s 0, SolveProof.eval_zero]
        omega
      · rw [rev]; simpa using hs

end Kernel.Der.Parts
