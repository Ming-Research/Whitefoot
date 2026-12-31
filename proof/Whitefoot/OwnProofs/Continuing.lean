module

public import Whitefoot.References

/-! # Reverse reachability of continuing paths [REF-1] -/

@[expose] public section


namespace Kernel.Continuing

variable {T : Type} {b : Body T} {h j i : Nat}

/-- Numbering needed by the reverse pass. -/
def Ordered (b : Body T) : Prop := ∀ h i, i ∈ backPreds b h → h ≤ i

def Edge (b : Body T) (i j : Nat) : Prop :=
  ∃ n, b.nodes[i]? = some n ∧ (j ∈ n.succ ∨ n.back = some j)

private theorem step {xs : List Nat} :
    i ∈ continuingStep b h xs ↔ i < b.nodes.length ∧ h ≤ i ∧
      (i ∈ xs ∨ ∃ j ∈ xs, Edge b i j) := by
  cases hn : b.nodes[i]? with
  | none => simp [continuingStep, hn, Edge]
  | some n =>
    cases hb : n.back with
    | none => simp [continuingStep, hn, hb, Edge, and_comm]
    | some k =>
      simp [continuingStep, hn, hb, Edge, and_comm, exists_or, and_or_left]

def Valid (b : Body T) (h : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ i ∈ xs, i < b.nodes.length ∧ h ≤ i

private theorem next_valid (b : Body T) (h : Nat) (xs : List Nat) :
    Valid b h (continuingStep b h xs) :=
  ⟨List.Pairwise.sublist List.filter_sublist List.nodup_range, fun _ hi => ⟨(step.mp hi).1, (step.mp hi).2.1⟩⟩

private theorem grows {xs : List Nat} (ok : Valid b h xs) : xs ⊆ continuingStep b h xs :=
  fun i hi => step.mpr ⟨(ok.2 i hi).1, (ok.2 i hi).2, .inl hi⟩

private theorem mono {xs ys : List Nat} (sub : xs ⊆ ys) :
    continuingStep b h xs ⊆ continuingStep b h ys := by
  intro i hi
  obtain ⟨lt, le, m⟩ := step.mp hi
  refine step.mpr ⟨lt, le, ?_⟩
  rcases m with m | ⟨j, hj, e⟩
  · exact .inl (sub m)
  · exact .inr ⟨j, sub hj, e⟩

def rounds (b : Body T) (h : Nat) (k : Nat) :=
  (List.range k).foldl (fun xs _ => continuingStep b h xs) (backPreds b h)

/-- Each round either has closed the set or has added at least one node. -/
private theorem progress (ord : Ordered b) (h : Nat) (k : Nat) :
    let xs := rounds b h k
    Valid b h xs ∧ backPreds b h ⊆ xs ∧ (continuingStep b h xs ⊆ xs ∨ k ≤ xs.length) := by
  induction k with
  | zero =>
    exact ⟨⟨List.Pairwise.sublist List.filter_sublist List.nodup_range, fun i hi => ⟨List.mem_range.mp (List.mem_filter.mp hi).1,
      ord h i hi⟩⟩, fun _ hi => hi, .inr (Nat.zero_le _)⟩
  | succ k ih =>
    let xs := rounds b h k
    have inc := grows ih.1
    simp only [rounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨next_valid _ _ _, fun _ hi => inc (ih.2.1 hi), ?_⟩
    by_cases closed : continuingStep b h xs ⊆ xs
    · exact .inl (mono closed)
    right
    obtain ⟨i, hi, fresh⟩ : ∃ i ∈ continuingStep b h xs, i ∉ xs := by
      apply Classical.byContradiction
      intro bad
      exact closed fun i hi => Classical.byContradiction fun fresh => bad ⟨i, hi, fresh⟩
    have more := (List.nodup_cons.mpr ⟨fresh, ih.1.1⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨hi, inc⟩)
    exact Nat.le_trans (Nat.succ_le_succ (ih.2.2.resolve_left closed)) more

theorem closed (ord : Ordered b) (h : Nat) :
    continuingStep b h (continuing b h) ⊆ continuing b h := by
  obtain ⟨ok, _, done | size⟩ := progress ord h b.nodes.length
  · exact done
  intro i hi
  apply Classical.byContradiction
  intro fresh
  have sub : i :: continuing b h ⊆ List.range b.nodes.length :=
    List.cons_subset.mpr ⟨List.mem_range.mpr (step.mp hi).1,
      fun j hj => List.mem_range.mpr (ok.2 j hj).1⟩
  have more := (List.nodup_cons.mpr ⟨fresh, ok.1⟩).length_le_of_subset sub
  rw [List.length_cons, List.length_range] at more
  exact Nat.not_succ_le_self _ (Nat.le_trans more size)

theorem back (ord : Ordered b) (hi : i ∈ backPreds b h) : i ∈ continuing b h :=
  (progress ord h b.nodes.length).2.1 hi

theorem before (ord : Ordered b) (le : h ≤ i) (e : Edge b i j) (hj : j ∈ continuing b h) :
    i ∈ continuing b h := by
  have lt := (List.getElem?_eq_some_iff.mp e.choose_spec.1).1
  exact closed ord h (step.mpr ⟨lt, le, .inr ⟨j, hj, e⟩⟩)

theorem nested (ord : Ordered b) (hj : j ∈ continuing b h) :
    continuing b j ⊆ continuing b h := by
  have le := ((progress ord h b.nodes.length).1.2 j hj).2
  have all (k : Nat) : rounds b j k ⊆ continuing b h := by
    induction k with
    | zero =>
      intro i hi
      have ge := ord j i hi
      obtain ⟨_, test⟩ := List.mem_filter.mp (show i ∈ backPreds b j from hi)
      apply before ord (Nat.le_trans le ge) _ hj
      cases hn : b.nodes[i]? with
      | none => simp [hn] at test
      | some n => exact ⟨n, hn, .inr (by simpa [hn] using test)⟩
    | succ k ih =>
      simp only [rounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro i hi
      obtain ⟨_, ge, mem | ⟨t, ht, edge⟩⟩ := step.mp hi
      · exact ih mem
      · exact before ord (Nat.le_trans le ge) edge (ih ht)
  exact all b.nodes.length

theorem rebound (ord : Ordered b) (head : h ∈ heads b) (hj : j ∈ continuing b h) :
    reboundAt b j ⊆ reboundAt b h := by
  unfold reboundAt
  rw [ite_eq_left (List.contains_iff_mem.mpr head)]
  split
  · intro x hx
    obtain ⟨i, hi, mem⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨i, nested ord hj hi, mem⟩
  · simp

theorem not_bound {x : String} {n : Node T} (head : h ∈ heads b)
    (fixed : x ∉ reboundAt b h) (hj : j ∈ continuing b h) (node : b.nodes[j]? = some n) :
    ∀ e ∈ n.evs, x ∉ e.boundRefs := by
  intro e he bound
  apply fixed
  unfold reboundAt
  rw [ite_eq_left (List.contains_iff_mem.mpr head)]
  refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
  rw [node]
  exact List.mem_flatMap.mpr ⟨e, he, bound⟩

end Kernel.Continuing
