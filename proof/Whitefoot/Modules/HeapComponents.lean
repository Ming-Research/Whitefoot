module

public import Whitefoot.TypeProof.ClosureWalk

/-!
# The component that introduces the heap requirement (part L13)

In a finite call graph closed under calls, the instances that require the
heap are those that reach a user of it. Among them, one that reaches the
fewest instances lies in a component no other requiring component is called
from, so MOD-17's search finds an introducing component, and that component
contains a user.
-/

@[expose] public section


namespace Kernel.Modules.HeapComponents

open L3 (mem_dedup dedup_nodup)

/-- Reachability along calls. -/
inductive Star (next : Inst → List Inst) : Inst → Inst → Prop
  | refl (i : Inst) : Star next i i
  | step {a b c : Inst} : b ∈ next a → Star next b c → Star next a c

theorem Star.trans {next : Inst → List Inst} {a b c : Inst} (h : Star next a b) (k : Star next b c) :
    Star next a c := by
  induction h with
  | refl => exact k
  | step e _ ih => exact .step e (ih k)

/-! ## Rounds of a growing step -/

/-- Rounds of a step that only adds elements of a finite list end in a list
the step leaves alone, once there are more rounds than elements to add. -/
private theorem rounds {α : Type} (step : List α → List α) (T : List α)
    (nd : ∀ s, (step s).Nodup) (grow : ∀ s, s ⊆ step s) (within : ∀ s, s ⊆ T → step s ⊆ T)
    (mono : ∀ s t, s ⊆ t → step s ⊆ step t) {β : Type} (ns : List β) (s : List α)
    (hs : s.Nodup) (sub : s ⊆ T) :
    let r := ns.foldl (fun s _ => step s) s
    r.Nodup ∧ r ⊆ T ∧ s ⊆ r ∧ (step r ⊆ r ∨ s.length + ns.length ≤ r.length) := by
  have stays : ∀ (ns : List β) (s : List α), step s ⊆ s →
      step (ns.foldl (fun s _ => step s) s) ⊆ ns.foldl (fun s _ => step s) s := by
    intro ns
    induction ns with
    | nil => exact fun _ h => h
    | cons n ns ih => exact fun s h => ih (step s) (mono _ _ h)
  induction ns generalizing s with
  | nil => exact ⟨hs, sub, fun _ h => h, .inr (by simp)⟩
  | cons n ns ih =>
    obtain ⟨a, b, c, e⟩ := ih (step s) (nd s) (within s sub)
    refine ⟨a, b, fun x hx => c (grow s hx), ?_⟩
    by_cases closed : step s ⊆ s
    · exact .inl (stays (n :: ns) s closed)
    · obtain ⟨x, hx, new⟩ : ∃ x, x ∈ step s ∧ x ∉ s := by
        apply Classical.byContradiction
        intro none
        exact closed fun x hx => Classical.byContradiction fun hn => none ⟨x, hx, hn⟩
      have more := (List.nodup_cons.mpr ⟨new, hs⟩).length_le_of_subset
        (List.cons_subset.mpr ⟨hx, grow s⟩)
      rw [List.length_cons] at more
      refine e.imp_right fun e => ?_
      rw [List.length_cons]
      simp only [List.foldl_cons]
      omega

private theorem closed_rounds {α : Type} (step : List α → List α) (T : List α)
    (nd : ∀ s, (step s).Nodup) (grow : ∀ s, s ⊆ step s) (within : ∀ s, s ⊆ T → step s ⊆ T)
    (mono : ∀ s t, s ⊆ t → step s ⊆ step t) (s : List α) (hs : s.Nodup) (sub : s ⊆ T) (ne : s ≠ []) :
    let r := (List.range T.length).foldl (fun s _ => step s) s
    r.Nodup ∧ r ⊆ T ∧ s ⊆ r ∧ step r ⊆ r := by
  obtain ⟨a, b, c, e⟩ := rounds step T nd grow within mono (List.range T.length) s hs sub
  refine ⟨a, b, c, e.resolve_right fun big => ?_⟩
  have small := a.length_le_of_subset b
  have pos : 0 < s.length := List.length_pos_iff.mpr ne
  rw [List.length_range] at big
  omega

variable {next : Inst → List Inst} {insts : List Inst}

/-! ## Reachable instances -/

def reachStep (next : Inst → List Inst) (insts s : List Inst) : List Inst :=
  dedup (s ++ s.flatMap fun x => (next x).filter insts.contains)

private theorem mem_reachStep {s : List Inst} {j : Inst} :
    j ∈ reachStep next insts s ↔ j ∈ s ∨ ∃ x ∈ s, j ∈ next x ∧ j ∈ insts := by
  simp only [reachStep, mem_dedup, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.contains_iff_mem]

private theorem reaches_only (ns : List Nat) (i : Inst) (s : List Inst) (h : ∀ j ∈ s, Star next i j) :
    ∀ j ∈ ns.foldl (fun s _ => reachStep next insts s) s, Star next i j := by
  induction ns generalizing s with
  | nil => exact h
  | cons n ns ih =>
    refine ih _ fun j hj => ?_
    rcases mem_reachStep.mp hj with hj | ⟨x, hx, e, _⟩
    · exact h j hj
    · exact (h x hx).trans (.step e (.refl j))

/-- The search from `i` finds what `i` reaches, each instance once. -/
theorem reaches_iff (closed : ∀ i ∈ insts, ∀ j ∈ next i, j ∈ insts) {i : Inst} (hi : i ∈ insts) :
    (reachesWithin next insts i).Nodup ∧ ∀ j, j ∈ reachesWithin next insts i ↔ Star next i j := by
  obtain ⟨nd, sub, start, stop⟩ := closed_rounds (reachStep next insts) insts
    (fun _ => dedup_nodup _) (fun _ _ h => mem_reachStep.mpr (.inl h))
    (fun s hs j hj => (mem_reachStep.mp hj).elim (fun h => hs h) fun ⟨_, _, _, h⟩ => h)
    (fun s t h j hj => mem_reachStep.mpr ((mem_reachStep.mp hj).imp (fun k => h k)
      fun ⟨x, hx, e⟩ => ⟨x, h hx, e⟩))
    [i] (by simp) (fun j hj => by rw [List.mem_singleton.mp hj]; exact hi) (by simp)
  refine ⟨nd, fun j => ⟨reaches_only (List.range insts.length) i [i]
    (fun j hj => by rw [List.mem_singleton.mp hj]; exact .refl i) j, fun h => ?_⟩⟩
  have grows : ∀ a b, Star next a b → a ∈ reachesWithin next insts i → b ∈ reachesWithin next insts i := by
    intro a b h
    induction h with
    | refl => exact id
    | @step a b c e _ ih =>
      intro ha
      exact ih (stop (mem_reachStep.mpr (.inr ⟨a, ha, e, closed a (sub ha) b e⟩)))
  exact grows i j h (start List.mem_cons_self)

theorem component_iff (closed : ∀ i ∈ insts, ∀ j ∈ next i, j ∈ insts) {i : Inst} (hi : i ∈ insts)
    (j : Inst) : j ∈ componentOf next insts i ↔ Star next i j ∧ Star next j i := by
  have within : ∀ {a b}, Star next a b → a ∈ insts → b ∈ insts := by
    intro a b h
    induction h with
    | refl => exact id
    | step e _ ih => exact fun ha => ih (closed _ ha _ e)
  unfold componentOf
  rw [List.mem_filter, (reaches_iff closed hi).2]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨h, ((reaches_iff closed (within h hi)).2 i).mp (List.contains_iff_mem.mp k)⟩
  · rintro ⟨h, k⟩
    exact ⟨h, List.contains_iff_mem.mpr (((reaches_iff closed (within h hi)).2 i).mpr k)⟩

/-! ## Requiring instances -/

def requireStep (next : Inst → List Inst) (insts s : List Inst) : List Inst :=
  dedup (s ++ insts.filter fun i => (next i).any s.contains)

private theorem mem_requireStep {s : List Inst} {j : Inst} :
    j ∈ requireStep next insts s ↔ j ∈ s ∨ j ∈ insts ∧ ∃ x ∈ next j, x ∈ s := by
  simp only [requireStep, mem_dedup, List.mem_append, List.mem_filter, List.any_eq_true,
    List.contains_iff_mem]

/-- With some user, a caller of a requiring instance requires the heap. -/
theorem requires_closed {users : List Inst} (nd : users.Nodup) (sub : users ⊆ insts) (ne : users ≠ []) :
    users ⊆ requiresSet next users insts ∧ requiresSet next users insts ⊆ insts ∧
      ∀ i ∈ insts, ∀ j ∈ next i, j ∈ requiresSet next users insts → i ∈ requiresSet next users insts := by
  obtain ⟨_, within, start, stop⟩ := closed_rounds (requireStep next insts) insts
    (fun _ => dedup_nodup _) (fun _ _ h => mem_requireStep.mpr (.inl h))
    (fun s hs j hj => (mem_requireStep.mp hj).elim (fun h => hs h) fun h => h.1)
    (fun s t h j hj => mem_requireStep.mpr ((mem_requireStep.mp hj).imp (fun k => h k)
      fun ⟨hi, x, e, hx⟩ => ⟨hi, x, e, h hx⟩))
    users nd sub ne
  exact ⟨start, within, fun i hi j e hj => stop (mem_requireStep.mpr (.inr ⟨hi, j, e, hj⟩))⟩

/-- An instance that requires the heap reaches a user. -/
theorem requires_reaches {users : List Inst} :
    ∀ i ∈ requiresSet next users insts, ∃ u ∈ users, Star next i u := by
  have go : ∀ (ns : List Nat) (s : List Inst), (∀ i ∈ s, ∃ u ∈ users, Star next i u) →
      ∀ i ∈ ns.foldl (fun s _ => requireStep next insts s) s, ∃ u ∈ users, Star next i u := by
    intro ns
    induction ns with
    | nil => exact fun _ h => h
    | cons n ns ih =>
      intro s h
      refine ih _ fun i hi => ?_
      rcases mem_requireStep.mp hi with hi | ⟨_, x, e, hx⟩
      · exact h i hi
      · obtain ⟨u, hu, w⟩ := h x hx
        exact ⟨u, hu, .step e w⟩
  exact go _ _ fun i hi => ⟨i, hi, .refl i⟩

/-! ## The introducing component -/

private theorem least {α : Type} (f : α → Nat) {xs : List α} (ne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => exact absurd rfl ne
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.le_refl _⟩
    | cons b xs =>
      obtain ⟨x, hx, min⟩ := ih (by simp)
      by_cases h : f a ≤ f x
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans h (min y hy)
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact min y hy

/-- Some instance's component introduces the requirement when there is a
user. -/
theorem introducing_exists (closed : ∀ i ∈ insts, ∀ j ∈ next i, j ∈ insts) {users : List Inst}
    (nd : users.Nodup) (sub : users ⊆ insts) (ne : users ≠ []) :
    ∃ i ∈ insts, introduces next (requiresSet next users insts) (componentOf next insts i) = true := by
  obtain ⟨start, within, back⟩ := requires_closed (next := next) nd sub ne
  have some : requiresSet next users insts ≠ [] := by
    cases users with
    | nil => exact absurd rfl ne
    | cons x xs => exact List.ne_nil_of_mem (start List.mem_cons_self)
  obtain ⟨i, hi, min⟩ := least (fun i => (reachesWithin next insts i).length) some
  have inside := within hi
  refine ⟨i, inside, ?_⟩
  have member := component_iff closed inside
  have stays : ∀ {a b}, Star next a b → a ∈ insts → b ∈ requiresSet next users insts →
      a ∈ requiresSet next users insts := by
    intro a b h
    induction h with
    | refl => exact fun _ h => h
    | step e _ ih => exact fun ha hb => back _ ha _ e (ih (closed _ ha _ e) hb)
  have at_ : ∀ {b}, Star next i b → b ∈ insts := by
    intro b h
    have := ((reaches_iff closed inside).2 b).mpr h
    have go : ∀ {a b}, Star next a b → a ∈ insts → b ∈ insts := by
      intro a b h
      induction h with
      | refl => exact id
      | step e _ ih => exact fun ha => ih (closed _ ha _ e)
    exact go h inside
  unfold introduces
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun x hx => ?_, fun x hx => List.all_eq_true.mpr fun y hy => ?_⟩
  · obtain ⟨to, from_⟩ := (member x).mp hx
    exact List.contains_iff_mem.mpr (stays from_ (at_ to) hi)
  · obtain ⟨to, from_⟩ := (member x).mp hx
    have toY : Star next i y := to.trans (.step hy (.refl y))
    by_cases inC : y ∈ componentOf next insts i
    · rw [List.contains_iff_mem.mpr inC, Bool.true_or]
    · have away : ¬ Star next y i := fun h => inC ((member y).mpr ⟨toY, h⟩)
      have not_ : y ∉ requiresSet next users insts := by
        intro hy'
        have few := min y hy'
        have ry := reaches_iff closed (at_ toY)
        have ri := reaches_iff closed inside
        have less := (List.nodup_cons.mpr ⟨fun h => away ((ry.2 i).mp h), ry.1⟩).length_le_of_subset
          (List.cons_subset.mpr ⟨(ri.2 i).mpr (.refl i),
            fun z hz => (ri.2 z).mpr (toY.trans ((ry.2 z).mp hz))⟩)
        rw [List.length_cons] at less
        omega
      have no : (requiresSet next users insts).contains y = false := by
        cases h : (requiresSet next users insts).contains y
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) not_
      rw [no]
      simp

/-- An introducing component contains a user. -/
theorem introducing_user (closed : ∀ i ∈ insts, ∀ j ∈ next i, j ∈ insts) {users : List Inst}
    (nd : users.Nodup) (sub : users ⊆ insts) (ne : users ≠ []) {i : Inst} (hi : i ∈ insts)
    (h : introduces next (requiresSet next users insts) (componentOf next insts i) = true) :
    ∃ x ∈ componentOf next insts i, x ∈ users := by
  obtain ⟨start, _, back⟩ := requires_closed (next := next) nd sub ne
  unfold introduces at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have own : i ∈ componentOf next insts i := (component_iff closed hi i).mpr ⟨.refl i, .refl i⟩
  obtain ⟨w, hw, path⟩ := requires_reaches i (List.contains_iff_mem.mp (h.1 i own))
  refine ⟨w, ?_, hw⟩
  have needs : ∀ {a b}, Star next a b → a ∈ insts → b ∈ users → a ∈ requiresSet next users insts := by
    intro a b k
    induction k with
    | refl => exact fun _ hb => start hb
    | step e _ ih => exact fun ha hb => back _ ha _ e (ih (closed _ ha _ e) hb)
  have go : ∀ {a b}, Star next a b → a ∈ insts → b ∈ users → a ∈ componentOf next insts i →
      b ∈ componentOf next insts i := by
    intro a b k
    induction k with
    | refl => exact fun _ _ h => h
    | @step a b c e rest ih =>
      intro ha hb inC
      have hb' := closed _ ha _ e
      have req := List.contains_iff_mem.mpr (needs rest hb' hb)
      have edge := List.all_eq_true.mp (h.2 a inC) b e
      rw [req] at edge
      exact ih hb' hb (List.contains_iff_mem.mp (by simpa using edge))
  exact go path hi hw own

end Kernel.Modules.HeapComponents
