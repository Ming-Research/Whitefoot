module

public import Whitefoot.DescribeProof.MemberRunScope
public import Whitefoot.DescribeProof.RootTypes.Names

/-!
# A name in scope is declared outside each statement around no position of its use (part L8, #2350)

The name lookup at a position finds what an earlier statement of an enclosing
block binds, or what an enclosing statement binds in its block
(`scope_shape`). A statement that does not strictly contain the position is
none of those that hide a declaration from it. So each name found is seen
outside that statement, one it declares itself included (`scopeOutside`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

private theorem lets_own : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    ∀ e ∈ letsBefore ss b j i env, e ∈ env ∨
      ∃ n s, j + n < i ∧ ss[n]? = some s ∧ e.1 ∈ bindsAfter s ∧ e.2 = binderName e.1 (b ++ [j + n])
  | [], _, _, _, _, _, h => .inl (by simpa only [letsBefore] using h)
  | s :: rest, b, j, i, env, e, h => by
    simp only [letsBefore] at h
    split at h
    · rename_i lt
      rcases lets_own rest b (j + 1) i _ e h with h | ⟨n, s', less, hs, hb, hr⟩
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨0, s, lt, rfl, List.mem_reverse.1 hx, rfl⟩
        · exact .inl h
      · refine .inr ⟨n + 1, s', by omega, by simpa using hs, hb, ?_⟩
        rw [hr, show j + 1 + n = j + (n + 1) by omega]
    · exact .inl h

/-- What a position of a block at `b` finds: a binding of an earlier statement
of a block around it, or one an enclosing statement makes in its block. -/
def Shown (ss : List Tree) (b pos : SPos) (e : String × String) : Prop :=
  (∃ c i j s, c ++ [i] <+: pos ∧ j < i ∧ stmtAt ss (c ++ [j]) = some s ∧ e.1 ∈ bindsAfter s ∧
    e.2 = binderName e.1 (b ++ (c ++ [j]))) ∨
  ∃ w k s, w ++ [k] <+: pos ∧ stmtAt ss w = some s ∧ k < (blocksOf s).length ∧ e.1 ∈ bindsIn s k ∧
    e.2 = binderName e.1 (b ++ (w ++ [k]))

theorem scope_shape : ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)) {t : Tree},
    stmtAt ss pos = some t → ∀ e ∈ scopeIn (fun _ _ => []) ss b pos env, e ∈ env ∨ Shown ss b pos e
  | [], _, _, _, _, at_, _, _ => by cases at_
  | [i], ss, b, env, _, _, e, mem => by
    simp only [scopeIn] at mem
    rcases lets_own ss b 0 i env e mem with old | ⟨n, s, lt, hs, hb, hr⟩
    · exact .inl old
    · refine .inr (.inl ⟨[], i, 0 + n, s, List.prefix_refl _, lt, ?_, hb, hr⟩)
      rw [Nat.zero_add]
      exact hs
  | i :: k :: rest, ss, b, env, t, at_, e, mem => by
    rw [stmtAt] at at_
    split at at_
    · next s there =>
      split at at_
      · next inner block =>
        simp only [scopeIn, there, block] at mem
        rcases scope_shape rest inner (b ++ [i, k]) _ at_ e mem with outer | deep
        · rcases List.mem_append.1 outer with bound | outer
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 bound
            exact .inr (.inr ⟨[i], k, s, ⟨rest, rfl⟩, there, (List.getElem?_eq_some_iff.1 block).1,
              List.mem_reverse.1 hx, rfl⟩)
          rcases List.mem_append.1 outer with no | before
          · exact absurd no List.not_mem_nil
          rcases lets_own ss b 0 i env e before with old | ⟨n, s', lt, hs, hb, hr⟩
          · exact .inl old
          · refine .inr (.inl ⟨[], i, 0 + n, s', ⟨k :: rest, rfl⟩, lt, ?_, hb, hr⟩)
            rw [Nat.zero_add]
            exact hs
        · rcases deep with ⟨c, i', j, s', ⟨more, eq⟩, lt, hs, hb, hr⟩ | ⟨w, k', s', ⟨more, eq⟩, hs, lt, hb, hr⟩
          · refine .inr (.inl ⟨i :: k :: c, i', j, s', ⟨more, by rw [← eq]; rfl⟩, lt, ?_, hb, ?_⟩)
            · show stmtAt ss (i :: k :: (c ++ [j])) = some s'
              simpa only [stmtAt, there, block] using hs
            · rw [hr]
              simp only [List.append_assoc, List.cons_append, List.nil_append]
          · refine .inr (.inr ⟨i :: k :: w, k', s', ⟨more, by rw [← eq]; rfl⟩, ?_, lt, hb, ?_⟩)
            · show stmtAt ss (i :: k :: w) = some s'
              simpa only [stmtAt, there, block] using hs
            · rw [hr]
              simp only [List.append_assoc, List.cons_append, List.nil_append]
      · cases at_
    · cases at_

variable {fn : SourceFn} {p q : SPos} {pi : PosInfo} {t : Tree} {e : String × String}

/-- What the function binds outside a statement is among the names seen there. -/
private theorem declared {z : SPos} {s : Tree} {scope : List String} {n : String} (at_ : stmtAt fn.body z = some s)
    (mem : n ∈ (if p.isPrefixOf z then [] else (bindsAfter s).map (binderName · z)) ++
      (List.range (blocksOf s).length).flatMap fun k =>
        if p.isPrefixOf (z ++ [k]) then [] else (bindsIn s k).map (binderName · (z ++ [k]))) :
    n ∈ namesOutside fn p scope := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  unfold boundOutside
  exact List.mem_flatMap.mpr ⟨z, mem_bodyPositions at_, by rw [at_]; exact mem⟩

/-- A name found at a position is seen outside each statement that does not
strictly contain the position. -/
theorem scopeOutside (found : stmtAt fn.body q = some t) (info : posInfo fn p = some pi)
    (mem : e ∈ scopeAt fn q) : e.2 ∈ namesOutside fn p pi.here ∨ (p <+: q ∧ p ≠ q) := by
  unfold posInfo at info
  obtain ⟨s0, at_, rfl⟩ := Option.map_eq_some_iff.mp info
  have oddP := Formed.stmtAt_length _ _ _ at_
  have oddQ := Formed.stmtAt_length _ _ _ found
  have own : e.2 ∈ (bindsAfter s0).reverse.map (binderName · p) ++ rootsBefore fn p →
      e.2 ∈ namesOutside fn p (scopeOfPoint fn p 0) := by
    intro here
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    unfold scopeOfPoint
    simpa [at_] using here
  unfold scopeAt at mem
  rcases scope_shape q fn.body [] _ found e mem with param | ⟨c, i, j, s, pre, lt, hs, hb, hr⟩ |
      ⟨w, k, s, pre, hs, lt, hb, hr⟩
  · left
    refine own (List.mem_append_right _ ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp param
    unfold rootsBefore
    exact List.mem_map.mpr ⟨(x, x), FormsProof.scope_keeps _ _ _ _ _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  · have hr : e.2 = binderName e.1 (c ++ [j]) := hr
    cases inside : p.isPrefixOf (c ++ [j]) with
    | false =>
      refine .inl (declared hs (List.mem_append_left _ ?_))
      rw [inside]
      exact List.mem_map.mpr ⟨e.1, hb, hr.symm⟩
    | true =>
      rcases List.prefix_concat_iff.mp (List.isPrefixOf_iff_prefix.mp inside) with same | low
      · left
        subst same
        cases at_.symm.trans hs
        exact own (List.mem_append_left _ (List.mem_map.mpr ⟨e.1, List.mem_reverse.mpr hb, hr.symm⟩))
      · refine .inr ⟨low.trans ((List.prefix_append c [i]).trans pre), fun same => ?_⟩
        have short := low.length_le
        have long := pre.length_le
        rw [List.length_append, List.length_singleton, ← same] at long
        omega
  · have hr : e.2 = binderName e.1 (w ++ [k]) := hr
    cases inside : p.isPrefixOf (w ++ [k]) with
    | false =>
      refine .inl (declared hs (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr lt, ?_⟩)))
      rw [inside]
      exact List.mem_map.mpr ⟨e.1, hb, hr.symm⟩
    | true =>
      have low := List.isPrefixOf_iff_prefix.mp inside
      refine .inr ⟨low.trans pre, fun same => ?_⟩
      have short := low.length_le
      have long := pre.length_le
      have oddW := Formed.stmtAt_length _ _ _ hs
      rw [List.length_append, List.length_singleton] at short long
      rw [← same] at long
      omega

#print axioms scopeOutside

end Kernel.DescribeProof.MemberStacks
