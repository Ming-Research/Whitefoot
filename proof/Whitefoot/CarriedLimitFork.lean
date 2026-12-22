import Whitefoot.CarriedLimit
import Whitefoot.CarriedProofs

/-!
# Repeated parts and the boxed fork

The type of a step INV-2 stops, because that type is already on the path, is
a nominal one in part L3's types (`repeated_named`). A chain of structs with
two boxed fields each doubles the paths of an invariant with each struct and
adds three ways (`fork_paths`, `fork_ways`).
-/

namespace Kernel

namespace CarryLimit

open Carry

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty}

/-- Every type on a path but the last has a step. -/
theorem path_steps {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty}
    (h : PathReaches base inp T p tys U) : ∀ u ∈ tys, u = U ∨ inp.steps u ≠ [] := by
  induction h with
  | root =>
    intro u hu
    exact Or.inl (List.mem_singleton.1 hu)
  | @step p tys U k s hp hk hty ih =>
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · rcases ih u hu with rfl | h
      · refine Or.inr fun he => ?_
        rw [he] at hk
        simp at hk
      · exact Or.inr h
    · exact Or.inl (List.mem_singleton.1 hu)

theorem stepsOf_named {inv : Inventory} {t : Ty} (h : stepsOf inv t ≠ []) :
    ∃ d ts cs, t = .named d ts cs := by
  cases t with
  | named d ts cs => exact ⟨d, ts, cs, rfl⟩
  | _ => exact absurd rfl h

/-! ## The fork -/

/-- A chain of structs `f 0` to `f n`. `f 0` declares one invariant with no
bound variable of its own, and its parts have no parts and declare nothing.
Each other struct has two fields, both a box of the struct below it, and the
box `b k` holds `f k`. -/
structure IsFork (base : RelSetting) (inp : CarryInputs base) (f b : Nat → base.Ty) (n : Nat) :
    Prop where
  leaf : ∀ s ∈ inp.steps (f 0), inp.steps s.ty = [] ∧ inp.declares s.ty = []
  declared : ∃ i, inp.declares (f 0) = [i] ∧ i.ownBinders = 0
  fields : ∀ k < n, inp.steps (f (k + 1)) = [.field "left" (b k), .field "right" (b k)]
  box : ∀ k < n, inp.steps (b k) = [.field "inner" (f k)]
  bare : ∀ k < n, inp.declares (f (k + 1)) = [] ∧ inp.declares (b k) = []
  structs : ∀ j ≤ n, ∀ k ≤ n, f j = f k → j = k
  boxes : ∀ j < n, ∀ k < n, b j = b k → j = k
  apart : ∀ j ≤ n, ∀ k < n, f j ≠ b k

variable {f b : Nat → base.Ty} {n : Nat}

/-- A path into the fork as far as `f k`: it has no subscript, and the types
on it are structs from `k` up and boxes from `k` up. -/
structure AtStruct (f b : Nat → base.Ty) (n k : Nat) (r : CarryPath base.Ty) : Prop where
  last : r.last = f k
  flat : subscriptsOf r.path = 0
  tys : ∀ u ∈ r.tys, (∃ j, k ≤ j ∧ j ≤ n ∧ u = f j) ∨ ∃ j, k ≤ j ∧ j < n ∧ u = b j

/-- The same as far as the box `b k`. -/
structure AtBox (f b : Nat → base.Ty) (n k : Nat) (r : CarryPath base.Ty) : Prop where
  last : r.last = b k
  flat : subscriptsOf r.path = 0
  tys : ∀ u ∈ r.tys, (∃ j, k < j ∧ j ≤ n ∧ u = f j) ∨ ∃ j, k ≤ j ∧ j < n ∧ u = b j

theorem flat_snoc {p : List (Nat × PartStep base.Ty)} (h : subscriptsOf p = 0) (k : Nat)
    (s : String) (t : base.Ty) : subscriptsOf (p ++ [(k, .field s t)]) = 0 := by
  rw [subscriptsOf_append, h, subscriptsOf_single]
  rfl

/-- The step to a field whose type is not on the path is taken. -/
theorem step_new (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) {r : CarryPath base.Ty}
    {s : String} {t : base.Ty} (k : Nat) (h : t ∉ r.tys) :
    stepOf base r (.field s t, k) =
      some { path := r.path ++ [(k, .field s t)], tys := r.tys ++ [t], last := t } := by
  refine stepOf_eq_some.2 ⟨?_, ?_, rfl⟩
  · intro u hu
    cases hs : base.sameTy t u with
    | false => exact hs
    | true =>
      refine absurd hu ?_
      rw [← (hsame t u).1 hs]
      exact h
  · rintro ⟨h, -⟩
    cases h

theorem from_struct (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (hf : IsFork base inp f b n)
    {k : Nat} (hk : k < n) : ∀ rs : List (CarryPath base.Ty), (∀ r ∈ rs, AtStruct f b n (k + 1) r) →
      (nextLevel base inp rs).length = rs.length * 2 ∧
        ∀ r ∈ nextLevel base inp rs, AtBox f b n k r
  | [], _ => ⟨rfl, fun r hr => absurd hr List.not_mem_nil⟩
  | r :: rs, h => by
    have hr := h r (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨ih1, ih2⟩ := from_struct hsame hf hk rs fun q hq => h q (List.mem_cons.2 (Or.inr hq))
    have hnew : b k ∉ r.tys := by
      intro hu
      rcases hr.tys _ hu with ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
      · exact hf.apart j h2 k hk h3.symm
      · have := hf.boxes k hk j h2 h3
        omega
    have hone : (inp.steps r.last).zipIdx.filterMap (stepOf base r) =
        [{ path := r.path ++ [(0, .field "left" (b k))], tys := r.tys ++ [b k], last := b k },
          { path := r.path ++ [(1, .field "right" (b k))], tys := r.tys ++ [b k], last := b k }] := by
      rw [hr.last, hf.fields k hk]
      show List.filterMap (stepOf base r) [(.field "left" (b k), 0), (.field "right" (b k), 1)] = _
      rw [List.filterMap_cons, step_new hsame 0 hnew]
      show _ :: List.filterMap (stepOf base r) [(.field "right" (b k), 1)] = _
      rw [List.filterMap_cons, step_new hsame 1 hnew]
      rfl
    have hall : nextLevel base inp (r :: rs) =
        (inp.steps r.last).zipIdx.filterMap (stepOf base r) ++ nextLevel base inp rs := by
      rw [nextLevel_eq, nextLevel_eq, List.flatMap_cons]
    rw [hall, hone]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, ih1]
      show 2 + rs.length * 2 = (rs.length + 1) * 2
      omega
    · intro q hq
      have htys : ∀ u ∈ r.tys ++ [b k],
          (∃ j, k < j ∧ j ≤ n ∧ u = f j) ∨ ∃ j, k ≤ j ∧ j < n ∧ u = b j := by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · rcases hr.tys u hu with ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
          · exact Or.inl ⟨j, by omega, h2, h3⟩
          · exact Or.inr ⟨j, by omega, h2, h3⟩
        · exact Or.inr ⟨k, Nat.le_refl k, hk, List.mem_singleton.1 hu⟩
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_cons.1 hq with hq | hq
        · rw [hq]
          exact ⟨rfl, flat_snoc hr.flat _ _ _, htys⟩
        · rw [List.mem_singleton.1 hq]
          exact ⟨rfl, flat_snoc hr.flat _ _ _, htys⟩
      · exact ih2 q hq

theorem from_box (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (hf : IsFork base inp f b n)
    {k : Nat} (hk : k < n) : ∀ rs : List (CarryPath base.Ty), (∀ r ∈ rs, AtBox f b n k r) →
      (nextLevel base inp rs).length = rs.length ∧
        ∀ r ∈ nextLevel base inp rs, AtStruct f b n k r
  | [], _ => ⟨rfl, fun r hr => absurd hr List.not_mem_nil⟩
  | r :: rs, h => by
    have hr := h r (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨ih1, ih2⟩ := from_box hsame hf hk rs fun q hq => h q (List.mem_cons.2 (Or.inr hq))
    have hnew : f k ∉ r.tys := by
      intro hu
      rcases hr.tys _ hu with ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
      · have := hf.structs k (by omega) j h2 h3
        omega
      · exact hf.apart k (by omega) j h2 h3
    have hone : (inp.steps r.last).zipIdx.filterMap (stepOf base r) =
        [{ path := r.path ++ [(0, .field "inner" (f k))], tys := r.tys ++ [f k], last := f k }] := by
      rw [hr.last, hf.box k hk]
      show List.filterMap (stepOf base r) [(.field "inner" (f k), 0)] = _
      rw [List.filterMap_cons, step_new hsame 0 hnew]
      rfl
    have hall : nextLevel base inp (r :: rs) =
        (inp.steps r.last).zipIdx.filterMap (stepOf base r) ++ nextLevel base inp rs := by
      rw [nextLevel_eq, nextLevel_eq, List.flatMap_cons]
    rw [hall, hone]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, ih1]
      show 1 + rs.length = rs.length + 1
      omega
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rw [List.mem_singleton.1 hq]
        refine ⟨rfl, flat_snoc hr.flat _ _ _, ?_⟩
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · rcases hr.tys u hu with ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
          · exact Or.inl ⟨j, by omega, h2, h3⟩
          · exact Or.inr ⟨j, h1, h2, h3⟩
        · exact Or.inl ⟨k, Nat.le_refl k, by omega, List.mem_singleton.1 hu⟩
      · exact ih2 q hq

/-- Paths to types with no parts and no declarations give nothing. -/
theorem from_leaves {rs : List (CarryPath base.Ty)}
    (h : ∀ r ∈ rs, inp.steps r.last = [] ∧ inp.declares r.last = []) :
    ∀ m, (reachLevels base inp m rs).flatMap (liftedAt base inp) = []
  | 0 => rfl
  | m + 1 => by
    have hnext : nextLevel base inp rs = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun q hq => ?_
      obtain ⟨r, hr, k, s, hk, -⟩ := mem_nextLevel.1 hq
      rw [(h r hr).1] at hk
      simp at hk
    have hempty : ∀ m, reachLevels base inp m [] = [] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => exact ih
    show (rs ++ reachLevels base inp m (nextLevel base inp rs)).flatMap _ = []
    rw [hnext, hempty, List.append_nil]
    refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
    obtain ⟨r, hr, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨k, i, hk, -⟩ := mem_liftedAt.1 hc
    rw [(h r hr).2] at hk
    simp at hk

theorem bare_level {rs : List (CarryPath base.Ty)} (h : ∀ r ∈ rs, inp.declares r.last = []) :
    rs.flatMap (liftedAt base inp) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, i, hk, -⟩ := mem_liftedAt.1 hc
  rw [h r hr] at hk
  simp at hk

theorem single_level {i : TypeInvariant} (hi : i.ownBinders = 0) :
    ∀ rs : List (CarryPath base.Ty),
      (∀ r ∈ rs, inp.declares r.last = [i] ∧ subscriptsOf r.path = 0) →
      (rs.flatMap (liftedAt base inp)).length = rs.length
  | [], _ => rfl
  | r :: rs, h => by
    obtain ⟨h1, h2⟩ := h r (List.mem_cons.2 (Or.inl rfl))
    have hone : liftedAt base inp r = [{ path := r.path, owner := r.last, rank := 0, inv := i }] := by
      rw [liftedAt_eq, h1]
      show List.filterMap (liftOf base r) [(i, 0)] = _
      rw [List.filterMap_cons, liftOf_eq_some.2 ⟨by rw [hi, h2]; exact Nat.zero_le 2, rfl⟩]
      rfl
    rw [List.flatMap_cons, List.length_append, hone,
      single_level hi rs fun q hq => h q (List.mem_cons.2 (Or.inr hq)), List.length_cons,
      List.length_cons]
    show 0 + 1 + _ = _
    omega

/-- From paths at `f k` the fork carries `2 ^ k` times as many invariants. -/
theorem fork_count (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (hf : IsFork base inp f b n) :
    ∀ (k m : Nat) (rs : List (CarryPath base.Ty)), k ≤ n → 2 * k < m →
      (∀ r ∈ rs, AtStruct f b n k r) →
      ((reachLevels base inp m rs).flatMap (liftedAt base inp)).length = rs.length * 2 ^ k
  | 0, m, rs, _, hm, h => by
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨i, hi, hb⟩ := hf.declared
    show ((rs ++ reachLevels base inp m (nextLevel base inp rs)).flatMap _).length = _
    rw [List.flatMap_append, from_leaves (rs := nextLevel base inp rs) ?_ m, List.append_nil,
      single_level hb rs fun r hr => ⟨by rw [(h r hr).last, hi], (h r hr).flat⟩, Nat.pow_zero,
      Nat.mul_one]
    intro q hq
    obtain ⟨r, hr, j, s, hj, -, -, rfl⟩ := mem_nextLevel.1 hq
    rw [(h r hr).last] at hj
    exact hf.leaf s (mem_of_getElem? _ _ _ hj)
  | k + 1, m, rs, hk, hm, h => by
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 + 1 := ⟨m - 2, by omega⟩
    obtain ⟨h1, h2⟩ := from_struct hsame hf (by omega) rs h
    obtain ⟨h3, h4⟩ := from_box hsame hf (by omega) _ h2
    show ((rs ++ (nextLevel base inp rs ++
      reachLevels base inp m (nextLevel base inp (nextLevel base inp rs)))).flatMap _).length = _
    rw [List.flatMap_append, List.flatMap_append, bare_level fun r hr => ?_,
      bare_level fun r hr => ?_, List.nil_append, List.nil_append,
      fork_count hsame hf k m _ (by omega) (by omega) h4, h3, h1, Nat.mul_assoc, Nat.pow_succ,
      Nat.mul_comm 2]
    · rw [(h2 r hr).last]
      exact (hf.bare k (by omega)).2
    · rw [(h r hr).last]
      exact (hf.bare k (by omega)).1

/-- The structs and boxes of the fork are instances of the program. -/
theorem fork_instances (hcl : Closed base inp) (hf : IsFork base inp f b n)
    (hT : f n ∈ inp.instances) :
    ∀ d k, k + d = n → f k ∈ inp.instances ∧ (k < n → b k ∈ inp.instances)
  | 0, k, hk => by
    have : k = n := hk
    subst this
    exact ⟨hT, fun h => absurd h (Nat.lt_irrefl _)⟩
  | d + 1, k, hk => by
    have ih := (fork_instances hcl hf hT d (k + 1) (by omega)).1
    have hb : b k ∈ inp.instances := by
      have := hcl.1 _ ih (.field "left" (b k))
        (by rw [hf.fields k (by omega)]; exact List.mem_cons.2 (Or.inl rfl))
      exact this
    refine ⟨?_, fun _ => hb⟩
    exact hcl.1 _ hb (.field "inner" (f k))
      (by rw [hf.box k (by omega)]; exact List.mem_cons.2 (Or.inl rfl))

/-- The structs and boxes of the fork, each once. -/
theorem fork_size (hcl : Closed base inp) (hf : IsFork base inp f b n)
    (hT : f n ∈ inp.instances) : 2 * n + 1 ≤ inp.instances.length := by
  classical
  have hin := fork_instances hcl hf hT
  have hnd : ((List.range (n + 1)).map f ++ (List.range n).map b).Nodup := by
    show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · refine pairwise_imp_mem ?_ List.nodup_range
      intro j hj k hk hne he
      rw [List.mem_range] at hj hk
      exact hne (hf.structs j (by omega) k (by omega) he)
    · refine pairwise_imp_mem ?_ List.nodup_range
      intro j hj k hk hne he
      rw [List.mem_range] at hj hk
      exact hne (hf.boxes j hj k hk he)
    · intro x hx y hy he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      rw [List.mem_range] at hj hk
      exact hf.apart j (by omega) k hk he
  have := List.Nodup.length_le_of_subset hnd (l₂ := inp.instances) (by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hk
      exact (hin (n - k) k (by omega)).1
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hk
      exact (hin (n - k) k (by omega)).2 hk)
  rw [List.length_append, List.length_map, List.length_map, List.length_range,
    List.length_range] at this
  omega

theorem fork_paths (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (hcl : Closed base inp)
    (hf : IsFork base inp f b n) (hT : f n ∈ inp.instances) (hn : 1 ≤ n) :
    (carriedPaths base inp (f n) (f 0) 0).length = 2 ^ n := by
  have hsize := fork_size hcl hf hT
  have hcount : (carried base inp (f n)).length = 2 ^ n := by
    have := fork_count hsame hf n (inp.instances.length + 1)
      [{ path := [], tys := [f n], last := f n }] (Nat.le_refl n) (by omega) (by
        intro r hr
        rw [List.mem_singleton.1 hr]
        refine ⟨rfl, rfl, ?_⟩
        intro u hu
        exact Or.inl ⟨n, Nat.le_refl n, Nat.le_refl n, List.mem_singleton.1 hu⟩)
    rw [List.length_singleton, Nat.one_mul] at this
    exact this
  rw [← hcount]
  unfold carriedPaths
  rw [List.filter_eq_self.2]
  intro c hc
  -- Every type on a path of the fork but `f 0` declares nothing.
  have hc := (mem_carried.1 hc).1
  cases hc with
  | @lifted p tys U k i hreach hk hle =>
    have hkind : ∀ {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty},
        PathReaches base inp (f n) p tys U →
          (∃ j ≤ n, U = f j) ∨ (∃ j < n, U = b j) ∨ (inp.steps U = [] ∧ inp.declares U = []) := by
      intro p tys U h
      induction h with
      | root => exact Or.inl ⟨n, Nat.le_refl n, rfl⟩
      | @step p tys U k s _ hk _ ih =>
        have hs := mem_of_getElem? _ _ _ hk
        rcases ih with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨h, -⟩
        · cases j with
          | zero => exact Or.inr (Or.inr (hf.leaf s hs))
          | succ j =>
            rw [hf.fields j (by omega)] at hs
            refine Or.inr (Or.inl ⟨j, by omega, ?_⟩)
            rcases List.mem_cons.1 hs with rfl | hs
            · rfl
            · rw [List.mem_singleton.1 hs]
              rfl
        · rw [hf.box j hj] at hs
          rw [List.mem_singleton.1 hs]
          exact Or.inl ⟨j, by omega, rfl⟩
        · rw [h] at hs
          exact absurd hs List.not_mem_nil
    have hU : U = f 0 := by
      rcases hkind hreach with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨-, h⟩
      · cases j with
        | zero => rfl
        | succ j =>
          rw [(hf.bare j (by omega)).1] at hk
          simp at hk
      · rw [(hf.bare j hj).2] at hk
        simp at hk
      · rw [h] at hk
        simp at hk
    subst hU
    obtain ⟨i', hi', -⟩ := hf.declared
    rw [hi'] at hk
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp at hk
    subst hk0
    have hp : p ≠ [] := by
      intro hp
      have := hf.structs 0 (Nat.zero_le n) n (Nat.le_refl n) (reach_nil hreach hp).2
      omega
    cases p with
    | nil => exact absurd rfl hp
    | cons a p => simp [(hsame _ _).2 rfl]

theorem fork_down (hf : IsFork base inp f b n) :
    ∀ k ≤ n, PartLeads base inp (f k) (f 0)
  | 0, _ => .refl _
  | k + 1, hk => by
    refine .step (s := .field "left" (b k))
      (by rw [hf.fields k (by omega)]; exact List.mem_cons.2 (Or.inl rfl)) ?_
    have hb : PartLeads base inp (b k) (f 0) := .step (s := .field "inner" (f k))
      (by rw [hf.box k (by omega)]; exact List.mem_cons.2 (Or.inl rfl)) (fork_down hf k (by omega))
    exact hb

theorem fork_reach (hf : IsFork base inp f b n) :
    ∀ d k, k + d = n → PartLeads base inp (f n) (f k) ∧ (k < n → PartLeads base inp (f n) (b k))
  | 0, k, hk => by
    have : k = n := hk
    subst this
    exact ⟨.refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  | d + 1, k, hk => by
    have trans : ∀ {x y z : base.Ty}, PartLeads base inp x y → PartLeads base inp y z →
        PartLeads base inp x z := by
      intro x y z h
      induction h with
      | refl => exact id
      | step hs _ ih => exact fun h => .step hs (ih h)
    have ih := (fork_reach hf d (k + 1) (by omega)).1
    have hb : PartLeads base inp (f n) (b k) := trans ih (.step (s := .field "left" (b k))
      (by rw [hf.fields k (by omega)]; exact List.mem_cons.2 (Or.inl rfl)) (.refl _))
    exact ⟨trans hb (.step (s := .field "inner" (f k))
      (by rw [hf.box k (by omega)]; exact List.mem_cons.2 (Or.inl rfl)) (.refl _)), fun _ => hb⟩

theorem fork_kinds (hf : IsFork base inp f b n) {x U : base.Ty} (h : PartLeads base inp x U) :
    ((∃ j ≤ n, x = f j) ∨ (∃ j < n, x = b j) ∨ (inp.steps x = [] ∧ inp.declares x = [])) →
      (∃ j ≤ n, U = f j) ∨ (∃ j < n, U = b j) ∨ (inp.steps U = [] ∧ inp.declares U = []) := by
  induction h with
  | refl => exact id
  | @step x d s hs _ ih =>
    intro hx
    refine ih ?_
    rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨h, -⟩
    · cases j with
      | zero => exact Or.inr (Or.inr (hf.leaf s hs))
      | succ j =>
        rw [hf.fields j (by omega)] at hs
        refine Or.inr (Or.inl ⟨j, by omega, ?_⟩)
        rcases List.mem_cons.1 hs with rfl | hs
        · rfl
        · rw [List.mem_singleton.1 hs]
          rfl
    · rw [hf.box j hj] at hs
      rw [List.mem_singleton.1 hs]
      exact Or.inl ⟨j, by omega, rfl⟩
    · rw [h] at hs
      exact absurd hs List.not_mem_nil

/-- The three ways of level `k`. -/
def forkWays (f b : Nat → base.Ty) (k : Nat) : List (base.Ty × Nat) :=
  [(f (k + 1), 0), (f (k + 1), 1), (b k, 0)]

theorem fork_ways (hf : IsFork base inp f b n) :
    Ways base inp (f n) (f 0) (3 * n) := by
  refine ⟨(List.range n).flatMap (forkWays f b), ?_, ?_, ?_⟩
  · refine pairwise_flatMap_of (R := (· ≠ ·)) ?_ ?_ List.nodup_range
    · intro k hk
      rw [List.mem_range] at hk
      have h1 := hf.apart (k + 1) (by omega) k hk
      simp [forkWays, h1]
    · intro j hj k hk hne x hx y hy he
      rw [List.mem_range] at hj hk
      subst he
      have h1 : f (j + 1) ≠ f (k + 1) := fun h => by
        have := hf.structs (j + 1) (by omega) (k + 1) (by omega) h
        omega
      have h2 := hf.apart (j + 1) (by omega) k hk
      have h3 := hf.apart (k + 1) (by omega) j hj
      have h4 : b j ≠ b k := fun h => hne (hf.boxes j hj k hk h)
      simp only [forkWays, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl
      · simp [h1, h2] at hy
      · simp [h1, h2] at hy
      · simp [h4, Ne.symm h3] at hy
  · rintro ⟨U, p⟩
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨k, hk, h⟩
      rw [List.mem_range] at hk
      have hr := fork_reach hf (n - k) k (by omega)
      have hr' := fork_reach hf (n - (k + 1)) (k + 1) (by omega)
      have hdown : PartLeads base inp (b k) (f 0) := .step (s := .field "inner" (f k))
        (by rw [hf.box k hk]; exact List.mem_cons.2 (Or.inl rfl)) (fork_down hf k (by omega))
      simp only [forkWays, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · cases h
        exact ⟨hr'.1, .field "left" (b k), by rw [hf.fields k hk] <;> rfl, hdown⟩
      · cases h
        exact ⟨hr'.1, .field "right" (b k), by rw [hf.fields k hk] <;> rfl, hdown⟩
      · cases h
        exact ⟨hr.2 hk, .field "inner" (f k), by rw [hf.box k hk] <;> rfl,
          fork_down hf k (by omega)⟩
    · rintro ⟨hU, s, hs, hd⟩
      dsimp only at hU hs
      have hmem := mem_of_getElem? _ _ _ hs
      rcases fork_kinds hf hU (Or.inl ⟨n, Nat.le_refl n, rfl⟩) with
        ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨h, -⟩
      · cases j with
        | zero =>
          -- A part of `f 0` leads to nothing but itself, which is not `f 0`.
          obtain ⟨h1, h2⟩ := hf.leaf s hmem
          obtain ⟨i, hi, -⟩ := hf.declared
          generalize hx : s.ty = x at h1 h2 hd
          generalize hy : f 0 = y at hi hd
          cases hd with
          | refl =>
            rw [h2] at hi
            cases hi
          | step h _ =>
            rw [h1] at h
            exact absurd h List.not_mem_nil
        | succ j =>
          refine ⟨j, List.mem_range.2 (by omega), ?_⟩
          rw [hf.fields j (by omega)] at hs
          match p, hs with
          | 0, _ => simp [forkWays]
          | 1, _ => simp [forkWays]
          | p + 2, hs => simp at hs
      · refine ⟨j, List.mem_range.2 hj, ?_⟩
        rw [hf.box j hj] at hs
        match p, hs with
        | 0, _ => simp [forkWays]
        | p + 1, hs => simp at hs
      · rw [h] at hmem
        exact absurd hmem List.not_mem_nil
  · have : ∀ l : List Nat, (l.flatMap (forkWays f b)).length = 3 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        show 3 + _ = _
        omega
    rw [this, List.length_range]

end CarryLimit

end Kernel
