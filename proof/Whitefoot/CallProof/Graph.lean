module

public import Whitefoot.Judge

/-!
# The vertices a body's entry reaches are closed under its edges (FN-11)

Each round of `bodyReach` that does not end the search adds a vertex, and a
numbered body has no more vertices than it counts, so the search ends with
every edge from a reached vertex going to a reached one.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {T K : Type}

theorem nodup_eraseDups : ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at ha
      simp at ha
    · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

/-- Distinct numbers below `n` are no more than `n`. -/
theorem length_le_of_below : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ v ∈ l, v < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl _
  | 0, v :: _, _, h => absurd (h v List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, l, nd, h => by
    have rest := length_le_of_below n (l.filter (· != n)) (nd.filter _) fun v hv => by
      obtain ⟨mem, ne⟩ := List.mem_filter.mp hv
      have ne : v ≠ n := by simpa using ne
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h v mem)) ne
    have drop : ∀ l : List Nat, l.Nodup → l.length ≤ (l.filter (· != n)).length + 1 := by
      intro l
      induction l with
      | nil => intro _; exact Nat.zero_le _
      | cons a l ih =>
        intro nd
        rw [List.nodup_cons] at nd
        by_cases e : a = n
        · subst e
          have same : l.filter (· != a) = l := by
            rw [List.filter_eq_self]
            intro b hb
            have : b ≠ a := fun e => nd.1 (e ▸ hb)
            simpa using this
          simp [same]
        · have keep : (a != n) = true := by simpa using e
          rw [List.filter_cons, ite_eq_left keep, List.length_cons, List.length_cons]
          exact Nat.succ_le_succ (ih nd.2)
    exact Nat.le_trans (drop l nd) (Nat.succ_le_succ rest)

theorem bodyReach_seen (b : BodyView T) : ∀ (fuel : Nat) (frontier seen : List Nat),
    ∀ v ∈ seen, v ∈ bodyReach b fuel frontier seen
  | 0, _, _, v, h => by simpa [bodyReach] using h
  | _ + 1, [], _, v, h => by simpa [bodyReach] using h
  | fuel + 1, _ :: _, _, v, h => by
    simp only [bodyReach]
    exact bodyReach_seen b fuel _ _ v (List.mem_append_left _ h)

theorem bodyReach_closed (b : BodyView T) (numbered : ∀ v < b.vertices, ∀ w ∈ b.succ v, w < b.vertices) :
    ∀ (fuel : Nat) (frontier seen : List Nat), (∀ v ∈ frontier, v ∈ seen) → seen.Nodup →
      (∀ v ∈ seen, v < b.vertices) → (∀ v ∈ seen, v ∈ frontier ∨ ∀ w ∈ b.succ v, w ∈ seen) →
      (frontier = [] ∨ b.vertices < seen.length + fuel) →
      ∀ v ∈ bodyReach b fuel frontier seen, ∀ w ∈ b.succ v, w ∈ bodyReach b fuel frontier seen
  | 0, frontier, seen, _, nd, below, done, room => by
    intro v hv w hw
    simp only [bodyReach] at hv ⊢
    rcases room with rfl | room
    · rcases done v hv with none_ | all
      · cases none_
      · exact all w hw
    · exact absurd (length_le_of_below _ _ nd below) (Nat.not_le_of_lt (by simpa using room))
  | fuel + 1, [], seen, _, _, _, done, _ => by
    intro v hv w hw
    simp only [bodyReach] at hv ⊢
    rcases done v hv with none_ | all
    · cases none_
    · exact all w hw
  | fuel + 1, x :: xs, seen, within, nd, below, done, room => by
    have room : b.vertices < seen.length + (fuel + 1) := by
      rcases room with none_ | room
      · cases none_
      · exact room
    simp only [bodyReach]
    generalize hnext : (((x :: xs).flatMap b.succ).filter fun n => !seen.contains n) = next
    have inNext : ∀ w, w ∈ next.eraseDups ↔ (∃ v ∈ x :: xs, w ∈ b.succ v) ∧ w ∉ seen := by
      intro w
      rw [List.mem_eraseDups, ← hnext, List.mem_filter, List.mem_flatMap]
      simp
    refine bodyReach_closed b numbered fuel next.eraseDups (seen ++ next.eraseDups)
      (fun v hv => List.mem_append_right _ hv) ?_ ?_ ?_ ?_
    · rw [List.nodup_append]
      refine ⟨nd, nodup_eraseDups _ _ (Nat.le_refl _), ?_⟩
      intro v hv w hw e
      exact ((inNext w).mp hw).2 (e ▸ hv)
    · intro v hv
      rcases List.mem_append.mp hv with old | new
      · exact below v old
      · obtain ⟨⟨u, hu, hs⟩, _⟩ := (inNext v).mp new
        exact numbered u (below u (within u hu)) v hs
    · intro v hv
      rcases List.mem_append.mp hv with old | new
      · refine .inr fun w hw => ?_
        by_cases seenW : w ∈ seen
        · exact List.mem_append_left _ seenW
        · rcases done v old with front | all
          · exact List.mem_append_right _ ((inNext w).mpr ⟨⟨v, front, hw⟩, seenW⟩)
          · exact absurd (all w hw) seenW
      · exact .inl new
    · cases hd : next.eraseDups with
      | nil => exact .inl rfl
      | cons y ys =>
        refine .inr ?_
        rw [List.length_append, List.length_cons]
        omega

/-- What `BodyView.numbered` says, read off. -/
theorem numbered_parts {b : BodyView T} (h : b.numbered = true) :
    b.entry < b.vertices ∧ ∀ v < b.vertices, ∀ w ∈ b.succ v, w < b.vertices := by
  simp only [BodyView.numbered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact h

/-- The body's entry is reachable. -/
theorem entry_reachable (b : BodyView T) : b.entry ∈ reachableVertices b :=
  bodyReach_seen b _ _ _ _ (List.mem_singleton.mpr rfl)

/-- On a numbered body an edge from a reachable vertex goes to one. -/
theorem reachable_succ {b : BodyView T} (h : b.numbered = true) {v w : Nat} (hv : v ∈ reachableVertices b)
    (hw : w ∈ b.succ v) : w ∈ reachableVertices b := by
  obtain ⟨entry, next⟩ := numbered_parts h
  refine bodyReach_closed b next b.vertices [b.entry] [b.entry] (fun _ h => h) (by simp) ?_ ?_ ?_ v hv w hw
  · intro v hv
    rw [List.mem_singleton.mp hv]
    exact entry
  · exact fun v hv => .inl hv
  · refine .inr ?_
    show b.vertices < 1 + b.vertices
    omega

/-! ## What acceptance gives of a body -/

variable [DecidableEq T] [TypeSys T] [ContractReads K] {prog : Prog T K} {states : String → Nat → OverlapAt T}

theorem accepted_fn (h : Accepted prog states) {fn : String} {f : Fn T K} (hf : prog.fn? fn = some f) :
    fnCheck prog (states f.name) f = none := h f (List.mem_of_find?_eq_some hf)

/-- A body of an accepted function passes FN-11, and each of its nodes the
rule of its kind. -/
theorem accepted_body (h : Accepted prog states) {fn : String} {f : Fn T K} {b : BodyView T}
    (hf : prog.fn? fn = some f) (hb : f.body = some b) :
    fn11Check b = none ∧ ∀ i, nodeCheck prog f.boundary (states f.name i) i (b.node i) = none := by
  have ok := accepted_fn h hf
  unfold fnCheck at ok
  rw [hb] at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i exits
    refine ⟨exits, fun i => ?_⟩
    split at ok
    · cases ok
    · rename_i none_
      rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at none_
      by_cases hi : i < b.nodes.length
      · exact none_ i (List.mem_range.mpr hi)
      · have other : b.node i = .other := by
          unfold BodyView.node
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          rfl
        rw [other]
        rfl

omit [DecidableEq T] [TypeSys T] in
/-- The normal exit of an accepted body is not reachable. -/
theorem exit_unreachable {b : BodyView T} (h : fn11Check b = none) : b.normalExit ∉ reachableVertices b := by
  intro mem
  unfold fn11Check at h
  dsimp only at h
  split at h
  · cases h
  · rw [ite_eq_left (by simpa using mem)] at h
    cases h

end CallProof
end Kernel
