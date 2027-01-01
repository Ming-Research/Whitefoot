module

public import Whitefoot.DescribeProof.JoinEdges
public import Whitefoot.ConcurrencyProof.OwedEdges

/-!
# Where a block's bindings are in scope (part L8, #2187)

A delivery crossing an atomic boundary must leave a binding of that
block. Block positions have even length. A let or a counted capture
has a statement position of odd length, so it cannot supply that name
in the scope outside the block.
-/

@[expose] public section


namespace Kernel.DescribeProof.BlockBindings

open JoinEdges

abbrev Scope := List (String × String)

private theorem kept (keeps : Tree → SPos → Scope) (x : String × String) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : Scope),
      x ∈ env → x ∈ scopeIn keeps ss b pos env
  | [], _, _, _, h => by simpa only [scopeIn] using h
  | [i], ss, b, env, h => by
    simp only [scopeIn]
    exact SiteResume.lets_keep ss b 0 i env x h
  | i :: k :: rest, ss, b, env, h => by
    have old := SiteResume.lets_keep ss b 0 i env x h
    simp only [scopeIn]
    split
    · split
      · exact kept keeps x rest _ _ _ (List.mem_append_right _ (List.mem_append_right _ old))
      · exact List.mem_append_right _ (List.mem_append_right _ old)
    · exact old

private theorem inside (keeps : Tree → SPos → Scope) (x : String) (k : Nat) (rest : SPos) (s : Tree) :
    ∀ (a : SPos) (ss : List Tree) (b : SPos) (env : Scope),
      stmtAt ss a = some s → x ∈ bindsIn s k →
      (x, binderName x (b ++ a ++ [k])) ∈ scopeIn keeps ss b (a ++ k :: rest) env
  | [], _, _, _, at_, _ => by cases at_
  | [i], ss, b, env, at_, hx => by
    change ss[i]? = some s at at_
    have mem : (x, binderName x (b ++ [i] ++ [k])) ∈ boundIn s k (b ++ [i, k]) := by
      rw [List.append_assoc]
      exact List.mem_map.mpr ⟨x, List.mem_reverse.mpr hx, rfl⟩
    simp only [List.cons_append, List.nil_append, scopeIn, at_]
    split
    · exact kept keeps _ rest _ _ _ (List.mem_append_left _ mem)
    · exact List.mem_append_left _ mem
  | i :: j :: tail, ss, b, env, at_, hx => by
    simp only [stmtAt] at at_
    split at at_
    · rename_i t found
      split at at_
      · rename_i block sub
        simp only [List.cons_append, scopeIn, found, sub]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          inside keeps x k rest s tail block (b ++ [i, j])
            (boundIn t j (b ++ [i, j]) ++ (keeps t (b ++ [i]) ++ letsBefore ss b 0 i env)) at_ hx
      · cases at_
    · cases at_

theorem before_inside {f : SourceFn} {pos a : SPos} {s : Tree} {x : String} {k : Nat}
    (at_ : stmtAt f.body a = some s) (hx : x ∈ bindsIn s k) (under : (a ++ [k]) <+: pos) :
    binderName x (a ++ [k]) ∈ rootsBefore f pos := by
  obtain ⟨rest, rfl⟩ := under
  unfold rootsBefore
  rw [List.append_assoc]
  exact List.mem_map.mpr ⟨_, inside _ x k rest s a f.body [] _ at_ hx, rfl⟩

variable {p : SPos} {x : String}

private theorem odd_ne (ne : p ≠ []) (even : p.length % 2 = 0) {q : SPos} (odd : q.length % 2 = 1)
    (y : String) : binderName y q ≠ binderName x p := by
  intro eq
  have nz : q ≠ [] := by rintro rfl; cases odd
  rw [binder_position nz ne eq] at odd
  omega

private theorem lets_out (ne : p ≠ []) (even : p.length % 2 = 0) {b : SPos} (base : b.length % 2 = 0) :
    ∀ (ss : List Tree) (j i : Nat) (env : Scope),
      binderName x p ∈ (letsBefore ss b j i env).map Prod.snd → binderName x p ∈ env.map Prod.snd
  | [], _, _, _, h => by simpa only [letsBefore] using h
  | s :: ss, j, i, env, h => by
    simp only [letsBefore] at h
    split at h
    · have mem := lets_out ne even base ss (j + 1) i _ h
      rw [List.map_append] at mem
      rcases List.mem_append.mp mem with local_ | old
      · obtain ⟨_, m, eq⟩ := List.mem_map.mp local_
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp m
        exact absurd eq (odd_ne ne even (q := b ++ [j]) (by simp; omega) y)
      · exact old
    · exact h

private theorem outer (ne : p ≠ []) (even : p.length % 2 = 0) (keeps : Tree → SPos → Scope)
    (fresh : ∀ t q, q.length % 2 = 1 → binderName x p ∉ (keeps t q).map Prod.snd) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : Scope), b.length % 2 = 0 →
      binderName x p ∈ (scopeIn keeps ss b pos env).map Prod.snd →
      binderName x p ∈ env.map Prod.snd ∨ p <+: b ++ pos
  | [], _, _, _, _, h => .inl h
  | [i], ss, b, env, base, h => by
    simp only [scopeIn] at h
    exact .inl (lets_out ne even base ss 0 i env h)
  | i :: k :: rest, ss, b, env, base, h => by
    simp only [scopeIn] at h
    split at h
    · rename_i t found
      have under : (b ++ [i, k]) <+: b ++ i :: k :: rest := ⟨rest, by simp⟩
      have step : binderName x p ∈ (boundIn t k (b ++ [i, k]) ++
          (keeps t (b ++ [i]) ++ letsBefore ss b 0 i env)).map Prod.snd ∨ p <+: b ++ i :: k :: rest := by
        split at h
        · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            outer ne even keeps fresh rest _ (b ++ [i, k]) _ (by simp; omega) h
        · exact .inl h
      rcases step with mem | below
      · simp only [List.map_append, List.mem_append] at mem
        rcases mem with bound | saved | old
        · obtain ⟨_, m, eq⟩ := List.mem_map.mp bound
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp m
          have same := binder_position (p := b ++ [i, k]) (x := y) (by simp) ne eq
          exact .inr (same ▸ under)
        · exact absurd saved (fresh t _ (by simp; omega))
        · exact .inl (lets_out ne even base ss 0 i env old)
      · exact .inr below
    · exact .inl (lets_out ne even base ss 0 i env h)

theorem before_under {f : SourceFn} {pos : SPos} (ne : p ≠ []) (even : p.length % 2 = 0)
    (local_ : binderName x p ∉ f.params) (mem : binderName x p ∈ rootsBefore f pos) : p <+: pos := by
  unfold rootsBefore at mem
  refine (outer ne even _ ?_ pos f.body [] _ rfl mem).resolve_left ?_
  · intro t q odd
    split
    · simp [countedCaptures, hiddenName, Ne.symm (odd_ne (x := x) ne even odd "#upper"),
        Ne.symm (odd_ne (x := x) ne even odd "#lower")]
    · simp
  · simpa [Function.comp_def] using local_

/-- The same holds of the names a statement can look up. -/
theorem scope_under {f : SourceFn} {pos : SPos} (ne : p ≠ []) (even : p.length % 2 = 0)
    (local_ : binderName x p ∉ f.params) (mem : binderName x p ∈ (scopeAt f pos).map Prod.snd) : p <+: pos := by
  unfold scopeAt at mem
  refine (outer ne even _ ?_ pos f.body [] _ rfl mem).resolve_left ?_
  · intro _ _ _
    simp
  · simpa [Function.comp_def] using local_

end Kernel.DescribeProof.BlockBindings
