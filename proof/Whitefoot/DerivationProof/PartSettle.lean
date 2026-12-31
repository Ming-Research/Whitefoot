module

public import Whitefoot.DerivationProof.PartTrials

/-! # Dropping trials of pairs settled at the root

Simulate a larger collection of pairs against a settled set of the ordinary
decision. No choice is probed in this comparison, since an additional pair
can make a join near. -/

@[expose] public section


namespace Kernel.Der.Parts

open Order

def expand (c : Ctx) (ps : List (Read × Read)) (gs : List Lit) : Ctx :=
  { c with pairs := ps ++ c.pairs, gains := gs ++ c.gains, choices := [] }

def Fixed (c : Ctx) (M : List Lit) (ps : List (Read × Read)) : Prop :=
  ∀ pr ∈ ps, pr ∈ c.pairs ∨ ∃ w ∈ pairCases pr, Supports c M w

variable {c : Ctx} {M N ls : List Lit} {ps : List (Read × Read)} {gs : List Lit}
  {trying : Bool} {low low' : List Lit → Bool}

theorem Fixed.mono (h : Fixed c M ps) (sub : M ⊆ N) : Fixed c N ps := by
  intro pr hp
  rcases h pr hp with h | ⟨w, hw, hs⟩
  · exact .inl h
  · exact .inr ⟨w, hw, hs.mono sub⟩

theorem Supports.clash (h : Supports c M ls) (hc : c.clash ls = true) : c.clash M = true :=
  follows_clash (fun l hl => (h l hl).follows) hc

theorem Supports.contra (h : Supports c M ls) (w : List Lit)
    (hc : c.contra ls w = true) : c.contra M w = true :=
  ((h.mono (List.sublist_append_left M w).subset).append
    (supports_sub (fun _ hm => List.mem_append_right _ hm))).clash hc

theorem Supports.entails (h : Supports c M ls) (l : Lit)
    (he : c.entails ls l = true) : c.entails M l = true :=
  List.all_eq_true.mpr fun w hw => h.contra w (List.all_eq_true.mp he w hw)

theorem Supports.live (h : Supports c M ls) {i : Impl} (hi : i ∈ c.live ls) : i ∈ c.live M := by
  obtain ⟨hm, he⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨hm, List.all_eq_true.mpr fun l hl =>
    h.entails l (List.all_eq_true.mp he l hl)⟩

theorem Trials.items (t : Trials c M ls low low') (h : Supports c M ls) (fixed : Fixed c M ps)
    {cs : List (List Lit)} (hi : cs ∈ (expand c ps gs).items ls) :
    Safe c M (leaves low ls cs) := by
  unfold Ctx.items at hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hi
        exact t.shared (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, h.live hm, rfl⟩)))) (t.supply.inst i (List.mem_filter.mp hm).1).2.2
      · exact t.shared (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hi)))
          (t.supply.defs _ hi)
    · obtain ⟨pr, hp, rfl⟩ := List.mem_map.mp hi
      have shared : pr ∈ c.pairs → Safe c M (leaves low ls (pairCases pr)) := fun hm =>
        t.shared (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pr, hm, rfl⟩)))
          (t.supply.pairs _ hm)
      rcases List.mem_append.mp hp with hp | hp
      · rcases fixed pr hp with hm | ⟨w, hw, hs⟩
        · exact shared hm
        · exact t.forced hw hs
      · exact shared hp
  · obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp hi
    exact t.literal (h l hl) he

theorem kept {src : Source} (st : Decide.Settled c trying low' M) (hs : src ∈ c.sources trying M)
    (ho : Offers c (c.left low' M src)) : Safe c M (c.left low' M src) := by
  obtain ⟨hne, hk⟩ := st.keeps hs
  refine ⟨hne, fun w hw => ?_⟩
  have hm : w ∈ c.left low' M src := by rw [hw]; exact List.mem_cons_self
  exact supports_sub (fun _ h => hk w hw (fun _ m => ho w hm m) _ h)

private theorem premise {i : Impl} {q : Lit} (st : Decide.Settled c trying low' M)
    (su : Supply c) (hi : i ∈ c.live M) (hq : q ∈ i.prem) :
    Safe c M (c.left low' M (.prem q)) := by
  have hs : Source.prem q ∈ c.sources trying M := by
    simp only [Ctx.sources, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr
      ⟨i, hi, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)))))
  apply kept st hs
  obtain ⟨h1, h2⟩ := (su.inst _ (List.mem_filter.mp hi).1).2.1 _ hq
  intro w hw
  unfold Ctx.left at hw
  rcases List.mem_append.mp hw with hw | hw
  · split at hw
    · cases hw
    obtain rfl := List.mem_singleton.mp hw
    simpa using h1
  · split at hw
    · cases hw
    obtain rfl := List.mem_singleton.mp hw
    simpa using h2

private theorem present {i : Impl} {q : Lit} (st : Decide.Settled c trying low' M)
    (su : Supply c) (hi : i ∈ c.live M) (hq : q ∈ i.prem) (h : Backed c M q) : q ∈ M := by
  rcases h.follows with hm | hf
  · exact hm
  have hp := premise st su hi hq
  have hk := st.keeps (src := .prem q) (by
    simp only [Ctx.sources, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr
      ⟨i, hi, List.mem_map.mpr ⟨q, hq, rfl⟩⟩))))))
  have he : c.left low' M (.prem q) = [[q]] := by
    have hn := hp.1
    simp only [Ctx.left, hf.entails, ↓reduceIte, List.append_nil] at hn ⊢
    split <;> simp_all
  exact hk.2 _ he (by simpa using ((su.inst _ (List.mem_filter.mp hi).1).2.1 _ hq).1) _ List.mem_cons_self

theorem safe_source (su : Supply c) (h : Supports c M ls) (fixed : Fixed c M ps)
    (st : Decide.Settled c trying low' M) (tr : trying = true → Trials c M ls low low')
    {src : Source} (hs : src ∈ (expand c ps gs).sources trying ls) :
    Safe c M ((expand c ps gs).left low ls src) := by
  unfold Ctx.sources at hs
  simp only [List.mem_append] at hs
  rcases hs with ((((hs | hs) | hs) | hs) | hs) | hs
  · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    apply (premise st su (h.live hi) hq).more
    exact Fewer.append (Fewer.unless (h.contra [q]) _) (Fewer.unless (h.entails q) _)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hi, hp⟩ := List.mem_filter.mp hi
    have hiv := h.live hi
    have hm : Source.concl i.concl ∈ c.sources trying M := by
      simp only [Ctx.sources, List.mem_append]
      refine .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hiv, ?_⟩, rfl⟩)))))
      exact List.all_eq_true.mpr fun q hq => List.contains_iff_mem.mpr
        (present st su hiv hq (h q (List.contains_iff_mem.mp (List.all_eq_true.mp hp q hq))))
    apply kept st hm
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    simpa using (su.inst _ (List.mem_filter.mp hiv).1).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hm : Source.fact i ∈ c.sources trying M := by
      simp only [Ctx.sources, List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨i, hi, rfl⟩))))
    apply Safe.more (kept st hm ?_)
    · exact Fewer.append (Fewer.refl [[i.concl]]) (Fewer.unless (fun h1 =>
        List.all_eq_true.mpr (fun q hq => h.entails q (List.all_eq_true.mp h1 q hq))) _)
    · intro w hw
      rw [Ctx.left] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simpa using su.fact i hi
      · split at hw
        · cases hw
        obtain rfl := List.mem_singleton.mp hw
        exact List.nil_subset _
  · obtain ⟨cs, hi, rfl⟩ := List.mem_map.mp hs
    have hm : Source.cases cs ∈ c.sources trying M := by
      simp only [Ctx.sources, List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.mpr ⟨cs, hi, rfl⟩)))
    apply Safe.more (kept st hm (fun w hw => su.defs _ hi w (List.mem_filter.mp hw).1))
    exact Fewer.filter (fun w => not_mono (h.contra w)) cs
  · simp [expand] at hs
  · cases trying with
    | false => cases hs
    | true =>
      obtain ⟨cs, hi, rfl⟩ := List.mem_map.mp hs
      exact (tr rfl).items h fixed hi

private theorem simulate_close (su : Supply c) (fixed : Fixed c M ps)
    (st : Decide.Settled c trying low' M)
    (tr : ∀ xs, Supports c M xs → trying = true → Trials c M xs low low') :
    ∀ n xs, (expand c ps gs).room xs < n → Supports c M xs →
      ((expand c ps gs).close trying low xs).isNone ≠ true
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, xs, hn, h => by
    rcases Decide.close_step (expand c ps gs) trying low xs with
      ⟨hc, _⟩ | ⟨_, ⟨_, he⟩ | ⟨hx, _⟩ | ⟨w, _, hx, hr, he⟩ | ⟨_, _, _, _, he⟩⟩
    · have h1 := h.clash hc
      rw [st.clash] at h1
      cases h1
    · rw [he]; exact Bool.false_ne_true
    · obtain ⟨src, hs, hl, _⟩ := Decide.next_some hx
      exact ((safe_source su h fixed st (tr xs h) hs).1 hl).elim
    · obtain ⟨src, hs, hl, hch⟩ := Decide.next_some hx
      rcases Decide.changes_true hch with h0 | ⟨v, hv, _⟩
      · cases h0
      cases hv
      have hw := (safe_source su h fixed st (tr xs h) hs).2 w hl
      rw [he]
      exact simulate_close su fixed st tr n _ (by omega) (h.append hw)
    · rw [he]; exact Bool.false_ne_true

private theorem settled_open {n : Nat} (st : Decide.Settled c true (c.refutes n) M) :
    c.refutes n M = false := by
  have hn : c.next true (c.refutes n) M = none := by
    cases h : c.next true (c.refutes n) M with
    | none => rfl
    | some left =>
      obtain ⟨src, hs, hl, hc⟩ := Decide.next_some h
      have h1 := st.still src hs
      rw [hl, hc] at h1
      cases h1
  cases h : c.refutes n M with
  | false => rfl
  | true =>
    have h1 : c.refutes (n + 1) M = true :=
      refutes_mono derTheorySetMonotone c n (n + 1) c.strat c.strat M M
        (Nat.le_succ _) (fun _ m => m) h
    simp [Ctx.refutes, Decide.close_eq c true (c.refutes n) M, st.clash, hn] at h1

theorem simulate (su : Supply c) (gs : List Lit) :
    ∀ n M ls, M ⊆ c.gains → Fixed c M ps → Supports c M ls →
      (expand c ps gs).refutes n ls = true → c.refutes n M = true := by
  intro n
  induction n with
  | zero =>
    intro M ls hg hf h hr
    rw [Ctx.refutes]
    cases he : c.close false (fun _ => false) M with
    | none => rfl
    | some N =>
      obtain ⟨sub, st⟩ := Decide.close_settled _ _ (Nat.lt_succ_self _) N he
      have hsub : M ⊆ N := fun _ m => sub _ m
      exact (simulate_close (gs := gs) (low := fun _ => false) su (hf.mono hsub) st
        (fun _ _ ht => by cases ht) _ ls (Nat.lt_succ_self _) (h.mono hsub) hr).elim
  | succ n ih =>
    intro M ls hg hf h hr
    rw [Ctx.refutes]
    cases he : c.close true (c.refutes n) M with
    | none => rfl
    | some N =>
      obtain ⟨sub, st⟩ := Decide.close_settled _ _ (Nat.lt_succ_self _) N he
      have hsub : M ⊆ N := fun _ m => sub _ m
      have hN := close_gains _ _ (Nat.lt_succ_self _) hg he
      have tr : ∀ xs, Supports c N xs → true = true →
          Trials c N xs ((expand c ps gs).refutes n) (c.refutes n) := by
        intro xs hx _
        refine ⟨st, hN, su, settled_open st, ?_⟩
        intro w v hv hw
        have hv' : N ⊆ N ++ v := (List.sublist_append_left _ _).subset
        apply ih _ _ _ ((hf.mono hsub).mono hv') ((hx.mono hv').append hw)
        intro l hl
        exact (List.mem_append.mp hl).elim (fun m => hN m) (fun m => hv m)
      exact (simulate_close (gs := gs) su (hf.mono hsub) st tr _ ls (Nat.lt_succ_self _)
        (h.mono hsub) hr).elim

end Kernel.Der.Parts
