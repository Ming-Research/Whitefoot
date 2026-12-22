import Whitefoot.CarriedLimitDecide

/-!
# The work of the limit on carried invariants

Each function of the procedure stays within the bound `CarriedLimit.lean`
gives it: a search, the children of a path and a completion for one path, and
the decision by the width of its levels, which an invariant's allowance
bounds before a level is expanded (`over_costs`).
-/

namespace Kernel

namespace CarryLimit

open Carry

/-! ## Sizes -/

theorem mem_sum_le {α : Type} (f : α → Nat) : ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · rw [h]
      omega
    · have := mem_sum_le f h
      omega

theorem flatMap_len {α β : Type} {f : α → List β} {m : Nat} : ∀ {l : List α},
    (∀ a ∈ l, (f a).length ≤ m) → (l.flatMap f).length ≤ l.length * m
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have h1 := h a (List.mem_cons.2 (Or.inl rfl))
    have h2 := flatMap_len fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem mapFrom_sum_le {α β : Type} {f : Nat → α → β} {φ : β → Nat} {ψ : α → Nat}
    (h : ∀ i a, φ (f i a) ≤ ψ a) : ∀ (l : List α) (i : Nat),
      ((mapFrom f i l).map φ).sum ≤ (l.map ψ).sum
  | [], _ => Nat.le_refl _
  | a :: l, i => by
    have h1 := h i a
    have h2 := mapFrom_sum_le h l (i + 1)
    show ((f i a :: mapFrom f (i + 1) l).map φ).sum ≤ _
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    omega

theorem mapFrom_sum_one {α β : Type} {f : Nat → α → β} {φ : β → Nat} {v : Nat}
    (h : ∀ i a, φ (f i a) ≤ if i = v then 1 else 0) : ∀ (l : List α) (i : Nat),
      ((mapFrom f i l).map φ).sum ≤ if i ≤ v then 1 else 0
  | [], _ => Nat.zero_le _
  | a :: l, i => by
    have h1 := h i a
    have h2 := mapFrom_sum_one h l (i + 1)
    show ((f i a :: mapFrom f (i + 1) l).map φ).sum ≤ _
    rw [List.map_cons, List.sum_cons]
    split at h1 <;> split at h2 <;> split <;> omega

section Costs

variable {Ty : Type} {g : CarryGraph Ty} {n e d : Nat}

/-- The graph has `n` types and at most `e` steps and `d` declarations. -/
structure Sized (g : CarryGraph Ty) (n e d : Nat) : Prop where
  size : g.size = n
  steps : g.stepCount ≤ e
  decls : g.declCount ≤ d

theorem stepsAt_le (v : Nat) : (g.stepsAt v).length ≤ g.stepCount := by
  cases hn : g.nodes[v]? with
  | none =>
    unfold CarryGraph.stepsAt
    rw [hn]
    exact Nat.zero_le _
  | some m =>
    rw [stepsAt_some hn]
    exact mem_sum_le (fun n : GNode Ty => n.steps.length) (node_mem hn)

theorem declsAt_le (v : Nat) : (g.declsAt v).length ≤ g.declCount := by
  cases hn : g.nodes[v]? with
  | none =>
    unfold CarryGraph.declsAt
    rw [hn]
    exact Nat.zero_le _
  | some m =>
    rw [declsAt_some hn]
    exact mem_sum_le (fun n : GNode Ty => n.decls.length) (node_mem hn)

theorem restrict_sized (h : Sized g n e d) (keep : Nat → Nat → Bool) :
    Sized (restrict g keep) n e d where
  size := by rw [restrict_size, h.size]
  steps := by
    refine Nat.le_trans ?_ h.steps
    exact mapFrom_sum_le (φ := fun n : GNode Ty => n.steps.length)
      (ψ := fun n : GNode Ty => n.steps.length) (fun _ _ => Nat.le_refl _) g.nodes.toList 0
  decls := by
    refine Nat.le_trans ?_ h.decls
    exact mapFrom_sum_le (φ := fun n : GNode Ty => n.decls.length)
      (ψ := fun n : GNode Ty => n.decls.length)
      (fun _ _ => List.length_filter_le _ _) g.nodes.toList 0

theorem plain_steps (v : Nat) (c : GDecl) : (plainGraph g v c).stepCount ≤ g.stepCount :=
  mapFrom_sum_le (φ := fun n : GNode Ty => n.steps.length)
    (ψ := fun n : GNode Ty => n.steps.length)
    (fun _ _ => Nat.le_of_eq (List.length_map _)) g.nodes.toList 0

theorem plain_decls (v : Nat) (c : GDecl) : (plainGraph g v c).declCount ≤ 1 := by
  refine Nat.le_trans (mapFrom_sum_one (v := v) (φ := fun n : GNode Ty => n.decls.length) ?_
    g.nodes.toList 0) ?_
  · intro i a
    by_cases h : i = v <;> simp [h]
  · split <;> omega

/-! ## One path -/

theorem search_costs (h1 : g.size = n) (h2 : g.stepCount ≤ e) (h3 : g.declCount ≤ d + 1)
    (B : List Nat) (hB : B.length ≤ n) : Costs (searchC g B) (searchBound n e d) := by
  unfold searchC
  refine Costs.mono (Costs.bind (costs_tick _ _) (Costs.bind (costs_tick _ _)
    (Costs.bind (costs_tick _ _) (Costs.bind (costs_tick _ _) (costs_pure _))))) ?_
  rw [h1]
  have e1 : n * B.length ≤ n * n := Nat.mul_le_mul_left _ hB
  have e2 : 3 * n * (n - B.length + 1) ≤ 3 * n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : 3 * g.stepCount * (n - B.length) ≤ 3 * e * n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (Nat.sub_le _ _)
  have e4 : 3 * g.declCount ≤ 3 * (d + 1) := Nat.mul_le_mul_left _ h3
  unfold searchBound
  omega

theorem Sized.search (h : Sized g n e d) {B : List Nat} (hB : Clean g.size B) :
    Costs (searchC g B) (searchBound n e d) :=
  search_costs h.size h.steps (Nat.le_succ_of_le h.decls) B (by rw [← h.size]; exact hB.length)

theorem flatMapC_costs {α β : Type} {k : Counter} {f : α → Counted (List β)} {c m : Nat} :
    ∀ {l : List α}, (∀ a ∈ l, Costs (f a) c ∧ (f a).val.length ≤ m) →
      Costs (flatMapC k f l) (l.length * (1 + c + m))
  | [], _ => by
    rw [flatMapC]
    exact Costs.mono (costs_pure _) (Nat.zero_le _)
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := h a (List.mem_cons.2 (Or.inl rfl))
    have ih := flatMapC_costs (k := k) fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    rw [flatMapC]
    refine Costs.mono (Costs.bind h1 (Costs.bind ih (Costs.bind (costs_tick _ _)
      (costs_pure _)))) ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem hits_len (h : Sized g n e d) (p : Prefix Ty) : (hitsOf g p).length ≤ d := by
  refine Nat.le_trans ?_ (Nat.le_trans (declsAt_le p.last) h.decls)
  unfold hitsOf CarryGraph.declsAt
  cases g.nodes[p.last]? with
  | none => exact Nat.le_refl _
  | some m => exact List.length_filterMap_le _ _

theorem hits_costs (h : Sized g n e d) (p : Prefix Ty) : Costs (hitsC g p) d := by
  unfold hitsC
  exact Costs.mono (Costs.bind (costs_tick _ _) (costs_pure _))
    (Nat.le_trans (declsAt_le p.last) h.decls)

theorem kids_costs (h : Sized g n e d) {p : Prefix Ty} (hp : Fine g.size p) :
    Costs (kidsC g p) (searchBound n e d + e) := by
  unfold kidsC
  refine Costs.mono (Costs.bind (h.search hp.clean) (Costs.bind (costs_tick _ _)
    (costs_pure _))) ?_
  have := Nat.le_trans (stepsAt_le p.last) h.steps
  omega

theorem kids_len (h : Sized g n e d) (p : Prefix Ty) : (kids g p).length ≤ e :=
  Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_trans (stepsAt_le p.last) h.steps)

theorem follow_costs (h : Sized g n e d) (t : Table) : ∀ (m : Nat) (p : Prefix Ty),
    Costs (followC g t m p) (m * e + d)
  | 0, p => by
    rw [followC]
    exact Costs.mono (Costs.bind (hits_costs h p) (costs_pure _)) (by omega)
  | m + 1, p => by
    rw [followC]
    have hs := Nat.le_trans (stepsAt_le p.last) h.steps
    refine Costs.mono (Costs.bind (b := m * e + d) (costs_tick _ _) ?_) (by
      rw [Nat.succ_mul]
      omega)
    split
    · exact Costs.mono (costs_pure _) (Nat.zero_le _)
    · exact follow_costs h t m _

theorem complete_costs (hg : Sound g) (h : Sized g n e d) {q : Nat × Prefix Ty} (hq : Near g q) :
    Costs (completeC g q.1 q.2) (completeBound n e d) := by
  have hlt := min_lt hg.targets q.1 hq.1.before hq.1.last_lt hq.2
  rw [h.size] at hlt
  unfold completeC completeBound
  refine Costs.mono (Costs.bind (h.search hq.1.before) (follow_costs h _ q.1 q.2)) ?_
  have : q.1 * e ≤ n * e := Nat.mul_le_mul_right _ (by omega)
  omega

theorem start_costs (h : Sized g n e d) : Costs (startC g) (searchBound n e d) := by
  unfold startC
  exact Costs.mono (Costs.bind (h.search ⟨List.nodup_nil, by simp⟩) (costs_pure _))
    (Nat.le_refl _)

/-! ## One invariant -/

theorem witness_costs (hg : Sound g) (h : Sized g n e d) {a A : Nat} (hA : a ≤ A)
    (found : List (Hit Ty)) {qs : List (Nat × Prefix Ty)} (hqs : ∀ q ∈ qs, Near g q) :
    Costs (witnessC g a found qs) ((A + 1) * (completeBound n e d + 2) + (A + 1)) := by
  unfold witnessC
  have hf : Costs (flatMapC .pathCells (fun p : Nat × Prefix Ty => do
      let h ← completeC g p.1 p.2
      pure h.toList) (qs.take (a + 1 - found.length)))
      ((qs.take (a + 1 - found.length)).length * (1 + completeBound n e d + 1)) := by
    refine flatMapC_costs fun q hq => ⟨?_, ?_⟩
    · exact Costs.mono (Costs.bind (complete_costs hg h (hqs q (List.mem_of_mem_take hq)))
        (costs_pure _)) (Nat.le_refl _)
    · show (completeC g q.1 q.2).val.toList.length ≤ 1
      cases (completeC g q.1 q.2).val <;> simp
  refine Costs.mono (Costs.bind hf (Costs.bind (costs_tick _ _) (costs_pure _))) ?_
  have h1 : (qs.take (a + 1 - found.length)).length ≤ A + 1 := by
    rw [List.length_take]
    omega
  have h2 := Nat.mul_le_mul_right (completeBound n e d + 2) h1
  rw [show 1 + completeBound n e d + 1 = completeBound n e d + 2 by omega]
  omega

theorem over_costs (hg : Sound g) (h : Sized g n e d) {a A : Nat} (hA : a ≤ A) {R L : Nat}
    (hR : (A + A * d + (A * e + 1)) + (A * (1 + d + d) + (A * kidsBound n e d + (A + A * d))) ≤ R)
    (hL : (A + A * d + (A * e + 1)) + ((A + 1) * (completeBound n e d + 2) + (A + 1)) ≤ L) :
    ∀ (k l : Nat) (found : List (Hit Ty)) (qs : List (Nat × Prefix Ty)), Level g l qs →
      found.length ≤ A + A * d → qs.length ≤ A * e + 1 → Costs (overC g a k found qs) (k * R + L)
  | 0, l, found, qs, hl, h1, h2 => by
    rw [overC]
    refine Costs.mono (Costs.bind (b := (A + 1) * (completeBound n e d + 2) + (A + 1))
      (costs_tick _ _) ?_) (by omega)
    split
    · exact Costs.mono (Costs.bind (witness_costs hg h hA found hl.near) (costs_pure _))
        (Nat.le_refl _)
    · exact Costs.mono (costs_pure _) (Nat.zero_le _)
  | k + 1, l, found, qs, hl, h1, h2 => by
    rw [overC]
    have hmul : (k + 1) * R = k * R + R := Nat.succ_mul k R
    by_cases hlt : a < found.length + qs.length
    · refine Costs.mono (Costs.bind (b := (A + 1) * (completeBound n e d + 2) + (A + 1))
        (costs_tick _ _) ?_) (by omega)
      rw [ite_eq_left hlt]
      exact Costs.mono (Costs.bind (witness_costs hg h hA found hl.near) (costs_pure _))
        (Nat.le_refl _)
    · have hq : qs.length ≤ A := by omega
      have hhits : Costs (flatMapC .pathCells (fun p : Nat × Prefix Ty => hitsC g p.2) qs)
          (A * (1 + d + d)) :=
        Costs.mono (flatMapC_costs fun q _ => ⟨hits_costs h q.2, hits_len h q.2⟩)
          (Nat.mul_le_mul_right _ hq)
      have hkids : Costs (flatMapC .pathCells (fun p : Nat × Prefix Ty => kidsC g p.2) qs)
          (A * kidsBound n e d) :=
        Costs.mono (flatMapC_costs fun q hq => ⟨kids_costs h (hl.near q hq).1, kids_len h q.2⟩)
          (Nat.mul_le_mul_right _ hq)
      have hv1 := flatMapC_val .pathCells (fun p : Nat × Prefix Ty => hitsC g p.2) qs
      have hv2 := flatMapC_val .pathCells (fun p : Nat × Prefix Ty => kidsC g p.2) qs
      have hrec := over_costs hg h hA hR hL k (l + 1)
        (found ++ (flatMapC .pathCells (fun p : Nat × Prefix Ty => hitsC g p.2) qs).val)
        (flatMapC .pathCells (fun p : Nat × Prefix Ty => kidsC g p.2) qs).val
        (by rw [hv2]; exact level_next hg hl)
        (by
          rw [hv1, List.length_append]
          have h3 : (qs.flatMap fun p => (hitsC g p.2).val).length ≤ qs.length * d :=
            flatMap_len fun q _ => hits_len h q.2
          have h4 : qs.length * d ≤ A * d := Nat.mul_le_mul_right _ hq
          omega)
        (by
          rw [hv2]
          have h3 : (qs.flatMap fun p => (kidsC g p.2).val).length ≤ qs.length * e :=
            flatMap_len fun q _ => kids_len h q.2
          have h4 : qs.length * e ≤ A * e := Nat.mul_le_mul_right _ hq
          omega)
      refine Costs.mono (Costs.bind
        (b := A * (1 + d + d) + (A * kidsBound n e d + ((A + A * d) + (k * R + L))))
        (costs_tick _ _) ?_) (by omega)
      rw [ite_eq_right hlt]
      exact Costs.bind hhits (Costs.bind hkids (Costs.bind
        (Costs.mono (costs_tick _ _) h1) hrec))

theorem ways_le (t : Table) : (wayList g t).length ≤ g.stepCount := by
  unfold wayList CarryGraph.stepCount
  induction g.nodes.toList with
  | nil => exact Nat.le_refl _
  | cons m ns ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons]
    have := List.length_filter_le (fun s : GStep Ty => (cell t s.to 0).isSome) m.steps
    omega

theorem ways_costs (h : Sized g n e d) (v : Nat) (c : GDecl) :
    Costs (waysC g v c) ((n + e) + (searchBound n e d + (n + e))) := by
  unfold waysC
  have hsz : (plainGraph g v c).size = n := by
    rw [← h.size]
    show (mapFrom _ 0 g.nodes.toList).toArray.size = g.nodes.size
    rw [List.size_toArray, mapFrom_length, Array.length_toList]
  have ht : g.size + g.stepCount ≤ n + e := Nat.add_le_add (Nat.le_of_eq h.size) h.steps
  refine Costs.mono (Costs.bind (Costs.mono (costs_tick _ _) ht) (Costs.bind
    (search_costs (n := n) (e := e) (d := d) hsz (Nat.le_trans (plain_steps v c) h.steps)
      (Nat.le_trans (plain_decls v c) (by omega)) [] (Nat.zero_le _))
    (Costs.bind (Costs.mono (costs_tick _ _) ht) (costs_pure _)))) (Nat.le_refl _)

theorem restrict_costs (h : Sized g n e d) (keep : List (Nat × Nat)) :
    Costs (restrictC g keep) (n + d * keep.length) := by
  unfold restrictC
  refine Costs.mono (Costs.bind (costs_tick _ _) (Costs.bind (costs_tick _ _)
    (costs_pure _))) ?_
  have := Nat.mul_le_mul_right keep.length h.decls
  have := h.size
  omega

theorem start_len (hg : Sound g) (h0 : 0 < g.size) : (startC g).val.length ≤ 1 := by
  rcases start_spec hg h0 with ⟨h, -⟩ | ⟨m, h, -⟩ <;> rw [h] <;> simp

theorem pair_costs (hg : Sound g) (h0 : 0 < g.size) (h : Sized g n e d) (v : Nat) (c : GDecl) :
    Costs (pairC g v c) (pairBound n e d) := by
  unfold pairC
  have hg' := restrict_sound hg fun a b => [(v, c.rank)].contains (a, b)
  have h' := restrict_sized h fun a b => [(v, c.rank)].contains (a, b)
  have h0' : 0 < (restrict g fun a b => [(v, c.rank)].contains (a, b)).size := by
    rw [restrict_size]
    exact h0
  have hA : carryFactor * (waysC g v c).val ≤ carryFactor * e :=
    Nat.mul_le_mul_left _ (Nat.le_trans (ways_le _) h.steps)
  have hover := over_costs hg' h' hA (Nat.le_refl _) (Nat.le_refl _)
    (restrict g fun a b => [(v, c.rank)].contains (a, b)).size 1 []
    (startC (restrict g fun a b => [(v, c.rank)].contains (a, b))).val (start_level hg' h0')
    (Nat.zero_le _) (Nat.le_trans (start_len hg' h0') (Nat.succ_le_succ (Nat.zero_le _)))
  rw [h'.size] at hover
  refine Costs.mono (Costs.bind (ways_costs h v c) (Costs.bind (restrict_costs h _)
    (Costs.bind (start_costs h') (Costs.bind (by
      show Costs (overC (restrict g fun a b => [(v, c.rank)].contains (a, b))
        (carryFactor * (waysC g v c).val)
        (restrict g fun a b => [(v, c.rank)].contains (a, b)).size [] _) _
      rw [h'.size]
      exact hover) (costs_pure _))))) ?_
  unfold pairBound overBound
  rw [List.length_singleton]
  omega

theorem pairs_len : (pairsOf g).length ≤ g.declCount := by
  have : ∀ (l : List (GNode Ty)) (i : Nat),
      ((mapFrom (fun v (n : GNode Ty) => if v == 0 then [] else n.decls.map fun d => (v, d))
        i l).flatten).length ≤ (l.map fun n => n.decls.length).sum := by
    intro l
    induction l with
    | nil => exact fun _ => Nat.le_refl _
    | cons a l ih =>
      intro i
      have h1 := ih (i + 1)
      show ((if i == 0 then [] else a.decls.map fun d => (i, d)) ++
        (mapFrom _ (i + 1) l).flatten).length ≤ _
      rw [List.length_append, List.map_cons, List.sum_cons]
      have h2 : (if (i == 0) = true then [] else a.decls.map fun d => (i, d)).length ≤
          a.decls.length := by
        split
        · exact Nat.zero_le _
        · exact Nat.le_of_eq (List.length_map _)
      omega
  exact this g.nodes.toList 0

theorem lift_costs {hs : List (Hit Ty)} (h : ∀ x ∈ hs, x.rpath.length ≤ n) :
    Costs (liftC hs) (hs.length * (n + 2)) := by
  unfold liftC
  refine Costs.mono (flatMapC_costs (c := n) (m := 1) fun x hx => ⟨?_, Nat.le_refl 1⟩) ?_
  · exact Costs.mono (Costs.bind (costs_tick _ _) (costs_pure _)) (h x hx)
  · rw [show 1 + n + 1 = n + 2 by omega]
    exact Nat.le_refl _

/-! ## Listing -/

theorem levels_costs (hg : Sound g) (h : Sized g n e d) {l : Nat} :
    ∀ (k i : Nat) (qs : List (Nat × Prefix Ty)), Level g i qs → g.size < i + k →
      (levels g k qs).length ≤ l →
      Costs (levelsC g k qs) (k * (l * (1 + d + d) + (l * kidsBound n e d + l)))
  | 0, _, _, _, _, _ => by
    rw [levelsC]
    exact Costs.mono (costs_pure _) (Nat.zero_le _)
  | k + 1, i, qs, hl, hi, hlen => by
    have hq := Nat.le_trans (level_le hg hl hi) hlen
    rw [levels_succ, List.length_append] at hlen
    have hv1 := flatMapC_val .pathCells (fun p : Nat × Prefix Ty => hitsC g p.2) qs
    have hv2 := flatMapC_val .pathCells (fun p : Nat × Prefix Ty => kidsC g p.2) qs
    have hrec := levels_costs hg h (l := l) k (i + 1)
      (flatMapC .pathCells (fun p : Nat × Prefix Ty => kidsC g p.2) qs).val
      (by rw [hv2]; exact level_next hg hl) (by omega)
      (by
        rw [hv2]
        exact Nat.le_trans (Nat.le_add_left _ _) hlen)
    have hhs : (flatMapC .pathCells (fun p : Nat × Prefix Ty => hitsC g p.2) qs).val.length ≤
        l := by
      rw [hv1]
      exact Nat.le_trans (Nat.le_add_right _ _) hlen
    rw [levelsC]
    refine Costs.mono (Costs.bind
      (Costs.mono (flatMapC_costs fun q _ => ⟨hits_costs h q.2, hits_len h q.2⟩)
        (Nat.mul_le_mul_right _ hq))
      (Costs.bind
        (Costs.mono (flatMapC_costs fun q hq => ⟨kids_costs h (hl.near q hq).1, kids_len h q.2⟩)
          (Nat.mul_le_mul_right _ hq))
        (Costs.bind hrec (Costs.bind (Costs.mono (costs_tick _ _) hhs) (costs_pure _))))) ?_
    rw [Nat.succ_mul]
    unfold kidsBound
    omega

theorem list_costs (hg : Sound g) (h0 : 0 < g.size) (h : Sized g n e d) :
    Costs (carriedC g) (listBound n e d (rootHits g).length) := by
  have hval : (levelsC g g.size (startC g).val).val = rootHits g := start_levels hg h0
  have hlev := levels_costs hg h (l := (rootHits g).length) g.size 1 (startC g).val
    (start_level hg h0) (by omega) (by rw [start_levels hg h0]; exact Nat.le_refl _)
  have hlift : Costs (liftC (levelsC g g.size (startC g).val).val)
      ((rootHits g).length * (n + 2)) := by
    rw [hval]
    refine lift_costs fun x hx => ?_
    obtain ⟨_, _, _, _, _, hx⟩ := hit_facts hg h0 hx
    rw [← h.size]
    exact hx
  unfold carriedC listBound
  rw [h.size] at hlev
  refine Costs.bind (start_costs h) (Costs.bind ?_ hlift)
  rw [h.size]
  exact hlev

theorem listBound_mono {l l' : Nat} (h : l ≤ l') : listBound n e d l ≤ listBound n e d l' := by
  unfold listBound
  have h1 := Nat.mul_le_mul_right (1 + d + d) h
  have h2 := Nat.mul_le_mul_right (kidsBound n e d) h
  have h3 := Nat.mul_le_mul_right (n + 2) h
  have h4 := Nat.mul_le_mul_left n (Nat.add_le_add h1 (Nat.add_le_add h2 h))
  exact Nat.add_le_add_left (Nat.add_le_add h4 h3) _

end Costs

/-! ## The decision -/

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {g : CarryGraph base.Ty}
  {n e d : Nat}

theorem overs_len (R : Represents base inp T g) (hnd : (rootHits g).Nodup) :
    ∀ q ∈ pairsOf g, (pairC g q.1 q.2).val.length ≤ 1 := by
  intro q _
  rcases pair_spec R hnd q.1 q.2 with ⟨h, -⟩ | ⟨hs, h, -⟩ <;> rw [h] <;> simp

theorem first_costs (R : Represents base inp T g) (h : Sized g n e d)
    {xs : List (Excess base.Ty)} (hx : xs.length ≤ d) :
    Costs (firstC g xs) ((n + d * d) + (searchBound n e d + completeBound n e d)) := by
  have hs := restrict_sound R.sound (keepOf xs)
  have h' := restrict_sized h (keepOf xs)
  have h0 : 0 < (restrict g (keepOf xs)).size := by rw [restrict_size]; exact R.pos
  unfold firstC
  refine Costs.bind (Costs.mono (restrict_costs h _) ?_) (Costs.bind (start_costs h') ?_)
  · rw [List.length_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hx) _
  · show Costs (match (startC (restrict g (keepOf xs))).val with
      | [] => pure none
      | p :: _ => completeC (restrict g (keepOf xs)) p.1 p.2) _
    rcases start_spec hs h0 with ⟨he, -⟩ | ⟨m, he, hn⟩
    · rw [he]
      exact Costs.mono (costs_pure _) (Nat.zero_le _)
    · rw [he]
      exact complete_costs hs h' hn

theorem report_costs (R : Represents base inp T g) (hnd : (rootHits g).Nodup)
    (h : Sized g n e d) (hx : (overs g).length ≤ d) {y : Hit base.Ty} (hy : y ∈ rootHits g) :
    Costs (reportC (overs g) y) (d + ((carryFactor * e + 1) * (n + 2) + n)) := by
  have hlen : ∀ x ∈ rootHits g, x.rpath.length ≤ n := by
    intro x hx
    obtain ⟨_, _, _, _, _, hx⟩ := hit_facts R.sound R.pos hx
    rw [← h.size]
    exact hx
  unfold reportC
  refine Costs.bind (Costs.mono (costs_tick _ _) hx) ?_
  split
  · exact Costs.mono (costs_pure _) (Nat.zero_le _)
  · rename_i x hf
    obtain ⟨c, -, -, hw, -, hspec⟩ := mem_overs R hnd (List.mem_of_find?_eq_some hf)
    obtain ⟨h1, -, h3⟩ := hspec
    refine Costs.mono (Costs.bind
      (lift_costs fun z hz => hlen z (List.mem_filter.1 (h3 z hz)).1)
      (Costs.bind (Costs.mono (costs_tick _ _) (hlen y hy)) (costs_pure _))) ?_
    have hwe : x.ways ≤ e := by
      rw [hw]
      exact Nat.le_trans (ways_le _) h.steps
    have h4 : x.hits.length ≤ carryFactor * e + 1 := by
      rw [h1]
      exact Nat.succ_le_succ (Nat.mul_le_mul_left _ hwe)
    have h5 := Nat.mul_le_mul_right (n + 2) h4
    omega

theorem decide_costs (R : Represents base inp T g) (hnd : (rootHits g).Nodup)
    (h : Sized g n e d) : Costs (carryLimitC g) (decideBound n e d) := by
  have hpairs : (pairsOf g).length ≤ d := Nat.le_trans pairs_len h.decls
  have hx : (overs g).length ≤ d := by
    unfold overs
    rw [flatMapC_val]
    refine Nat.le_trans (flatMap_len (m := 1) (overs_len R hnd)) ?_
    omega
  have hall : Costs (flatMapC .pathCells (fun q => pairC g q.1 q.2) (pairsOf g))
      (d * (pairBound n e d + 2)) := by
    refine Costs.mono (flatMapC_costs fun q hq =>
      ⟨pair_costs R.sound R.pos h q.1 q.2, overs_len R hnd q hq⟩) ?_
    rw [show 1 + pairBound n e d + 1 = pairBound n e d + 2 by omega]
    exact Nat.mul_le_mul_right _ hpairs
  have hlast : ∀ o, (firstC g (overs g)).val = o →
      Costs (match o with
        | none => (pure none : Counted (Option (Refusal base.Ty)))
        | some y => reportC (overs g) y) (d + ((carryFactor * e + 1) * (n + 2) + n)) := by
    intro o ho
    cases o with
    | none => exact Costs.mono (costs_pure _) (Nat.zero_le _)
    | some y =>
      rw [first_spec R] at ho
      exact report_costs R hnd h hx (List.mem_of_find?_eq_some ho)
  have ht : g.size + g.declCount ≤ n + d := Nat.add_le_add (Nat.le_of_eq h.size) h.decls
  unfold carryLimitC decideBound
  refine Costs.bind (Costs.mono (costs_tick _ _) ht) (Costs.bind hall
    (Costs.bind (Costs.mono (costs_tick _ _) hx) (Costs.bind (first_costs R h hx) ?_)))
  have hgoal := hlast _ rfl
  revert hgoal
  show Costs (match (firstC g (overs g)).val with
    | none => (pure none : Counted (Option (Refusal base.Ty)))
    | some y => reportC (overs g) y) _ → Costs (match (firstC g (overs g)).val with
    | none => (pure none : Counted (Option (Refusal base.Ty)))
    | some y => reportC (overs g) y) _
  exact id

end CarryLimit

end Kernel
