module

public import Whitefoot.DerivationProof.Compose

/-! # The literals shared sources can add to the whole -/

@[expose] public section


namespace Kernel.Der.Parts

def Offers (c : Ctx) (cs : List (List Lit)) : Prop := ∀ w ∈ cs, w ⊆ c.gains

structure Supply (c : Ctx) : Prop where
  fact : ∀ i ∈ c.facts, i.concl ∈ c.gains
  inst : ∀ i ∈ c.insts, i.concl ∈ c.gains ∧
    (∀ q ∈ i.prem, q ∈ c.gains ∧ q.neg ∈ c.gains) ∧ Offers c (implCases i)
  defs : ∀ cs ∈ c.defs, Offers c cs
  pairs : ∀ pr ∈ c.pairs, Offers c (pairCases pr)
  lits : ∀ l ∈ c.gains, ∀ cs, litCases l = some cs → Offers c cs

private theorem terminal {l j : Lit} {w : List Lit}
    (hw : w ∈ (litCases l).getD []) (hj : j ∈ w) : litCases j = none := by
  cases l with
  | ne e =>
    simp [litCases, sides] at hw
    rcases hw with rfl | rfl <;> obtain rfl := List.mem_singleton.mp hj <;> rfl
  | inSet e s =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (show w ∈ s.map (fun m => [Lit.eq (e - Affine.ofConst m)]) from hw)
    obtain rfl := List.mem_singleton.mp hj
    rfl
  | excl e s =>
    change w ∈ gaps e s at hw
    cases s with
    | nil =>
      obtain rfl := List.mem_singleton.mp hw
      cases hj
    | cons a t =>
      rw [gaps, List.mem_append, List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · obtain rfl := List.mem_singleton.mp hw
        obtain rfl := List.mem_singleton.mp hj
        rfl
      · obtain ⟨ab, _, h⟩ := List.mem_filterMap.mp hw
        split at h
        · cases h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl <;> rfl
        · cases h
      · obtain rfl := List.mem_singleton.mp hw
        obtain rfl := List.mem_singleton.mp hj
        rfl
  | _ => simp [litCases] at hw

def bare (e : Elab) (s : Strategy) : Ctx := { e.ctx s with choices := [] }

theorem supply (e : Elab) (s : Strategy) : Supply (bare e s) := by
  let ps := (e.ctx s).pairs
  have src : e.source ps ⊆ (bare e s).gains := fun _ h => List.mem_append_left _ h
  constructor
  · intro i hi
    apply src
    unfold Elab.source
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))))
  · intro i hi
    have key : ∀ l ∈ i.concl :: (i.prem ++ i.prem.map Lit.neg ++ (i.prem.flatMap failing).flatten),
        l ∈ (bare e s).gains := by
      intro l hl
      apply src
      unfold Elab.source
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hl⟩))))
    have hc := key _ List.mem_cons_self
    have hp : ∀ q ∈ i.prem, q ∈ (bare e s).gains ∧ q.neg ∈ (bare e s).gains := by
      intro q hq
      exact ⟨key _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hq))),
        key _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))))⟩
    refine ⟨hc, hp, ?_⟩
    intro w hw l hl
    rcases List.mem_cons.mp hw with rfl | hw
    · rcases List.mem_append.mp hl with hl | hl
      · exact (hp _ hl).1
      · obtain rfl := List.mem_singleton.mp hl
        exact hc
    · exact key _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨w, hw, hl⟩)))
  · intro cs hcs w hw l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hcs
    apply src
    unfold Elab.source
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨d, hd, List.mem_flatten.mpr ⟨w, hw, hl⟩⟩)))
  · intro pr hp w hw l hl
    apply src
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hp, List.mem_flatten.mpr ⟨w, hw, hl⟩⟩)
  · intro l hl cs hc w hw j hj
    change l ∈ e.gains ps at hl
    rcases List.mem_append.mp hl with hl | hl
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨l, hl, List.mem_flatten.mpr ⟨w, ?_, hj⟩⟩
      rw [hc]
      exact hw
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hl
      obtain ⟨v, hv, hm⟩ := List.mem_flatten.mp ha
      rw [terminal (l := a) hv hm] at hc
      cases hc

theorem close_gains {c : Ctx} {t : Bool} {lower : List Lit → Bool} {M : List Lit} :
    ∀ (n : Nat) (ls : List Lit), c.room ls < n → ls ⊆ c.gains →
      c.close t lower ls = some M → M ⊆ c.gains
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, ls, hn, hg, he => by
    rcases Decide.close_step c t lower ls with
      ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩ | ⟨w, rest, hx, hr, h⟩ | ⟨_, _, _, _, h⟩⟩
    · rw [h] at he; cases he
    · rw [h] at he; cases he; exact hg
    · rw [h] at he; cases he
    · obtain ⟨_, _, _, hch⟩ := Decide.next_some hx
      rcases Decide.changes_true hch with h0 | ⟨v, heq, hv, _⟩
      · cases h0
      cases heq
      rw [h] at he
      apply close_gains n (ls ++ w) (by omega) _ he
      intro l hl
      exact (List.mem_append.mp hl).elim (fun a => hg a) (hv l)
    · rw [h] at he; cases he; exact hg

end Kernel.Der.Parts
