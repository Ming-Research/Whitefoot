module

public import Whitefoot.ConcurrencyProof.OwedEdges
public import Whitefoot.DescribeProof.Forms.Returning.ScopeNames
public import Whitefoot.DescribeProof.Forms.Returning.ScopeWalk

/-!
# Where a binding in scope is made (part L8, #2124)

A binding in scope before a statement is a parameter, one made by a statement
earlier in a block around it, or one a statement around it makes for its block
(`Earlier`). Each has its position in its name, so no statement's own binding is
in scope before the statement or inside it (`own_apart`).

`Based` says a root is in scope before a statement and is not the result of a
starting call whose join is still owed there; `Settled` says the same at a point.
Where a walk arrives at such a point, the root is based at the statement the walk
starts from, or that statement binds it (`follow_settled`, `enter_settled`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (leavingScope)
open _root_.Kernel.OwedJoins

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos q : SPos} {s s0 : Tree} {z : String} {k : Nat}

/-! ## The position in a name -/

/-- Where a root in scope before the statement at `pos` is made. -/
inductive Earlier (f : SourceFn) (z : String) (pos : SPos) : Prop
  | param (h : z ∈ f.params)
  | stmt {c : SPos} {n j : Nat} {r : SPos} {x : String} (name : z = binderName x (c ++ [n])) (lt : n < j)
      (at_ : pos = c ++ j :: r)
  | block {q r : SPos} {k : Nat} {x : String} (odd : q.length % 2 = 1) (name : z = binderName x (q ++ [k]))
      (at_ : pos = q ++ r)
  | capture {q r : SPos} (name : z ∈ countedCaptures q) (at_ : pos = q ++ r)

theorem Earlier.under (h : Earlier f z q) (r : SPos) : Earlier f z (q ++ r) := by
  cases h with
  | param h => exact .param h
  | stmt name lt at_ => exact .stmt name lt (by rw [at_, List.append_assoc, List.cons_append])
  | block odd name at_ => exact .block odd name (by rw [at_, List.append_assoc])
  | capture name at_ => exact .capture name (by rw [at_, List.append_assoc])

theorem before_earlier : ∀ (n : Nat) (pos : SPos) (s : Tree), pos.length ≤ n → stmtAt f.body pos = some s →
    z ∈ rootsBefore f pos → Earlier f z pos
  | 0, pos, s, le, stands, _ => by
    have := stmtAt_length _ _ _ stands
    omega
  | n + 1, pos, s, le, stands, mem => by
    obtain ⟨eq, even, ss, block⟩ := stands_in stands
    generalize pos.dropLast = b at eq even block
    generalize pos.getLast?.getD 0 = j at eq
    subst eq
    rcases (mem_before block).1 (show z ∈ before f b j from mem) with first | ⟨i, t, x, _, lt, _, name⟩
    · rcases List.eq_nil_or_concat b with rfl | ⟨q, k, rfl⟩
      · refine .param ?_
        have first : z ∈ rootsBefore f [0] := first
        simpa [rootsBefore, scopeIn, RootTypes.lets_zero] using first
      · rw [List.concat_eq_append] at first block even ⊢
        rw [blockAt_snoc] at block
        obtain ⟨t, there, blk⟩ := Option.bind_eq_some_iff.1 block
        have odd := stmtAt_length _ _ _ there
        rcases (mem_inside there blk).1 first with inside | inside | inside
        · obtain ⟨e, there, rfl⟩ := List.mem_map.1 inside
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 there
          exact .block (r := [k, j]) odd rfl (by simp)
        · unfold captured at inside
          split at inside
          · exact .capture (r := [k, j]) inside (by simp)
          · cases inside
        · have := before_earlier n q t (by
            simp only [List.concat_eq_append, List.length_append, List.length_singleton] at le
            omega) there inside
          have := this.under [k, j]
          rwa [show q ++ [k, j] = q ++ [k] ++ [j] by simp] at this
    · exact .stmt (r := []) name lt rfl

section Names

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

/-- A statement's own binding is not in scope before the statement, nor before
one inside it. -/
theorem own_apart (mem : z ∈ own f q) (stands : stmtAt f.body pos = some s) (under : ∃ r, pos = q ++ r) :
    z ∉ rootsBefore f pos := by
  intro before_
  obtain ⟨r, rfl⟩ := under
  unfold own at mem
  cases at_ : stmtAt f.body q with
  | none =>
    rw [at_] at mem
    cases mem
  | some t =>
    rw [at_] at mem
    obtain ⟨x, binds, rfl⟩ := List.mem_map.1 mem
    have odd := stmtAt_length _ _ _ at_
    have some_ : q ≠ [] := fun e => by
      rw [e] at odd
      cases odd
    rcases before_earlier _ _ _ (Nat.le_refl _) stands before_ with h | ⟨name, lt, eq⟩ | ⟨odd', name, eq⟩ | ⟨name, eq⟩
    · exact RootTypes.param_binder reads hf h _ _ rfl
    · next c n j r' x' =>
      have same := binder_position some_ (by simp) name
      rw [same, List.append_assoc] at eq
      have := (List.cons.inj (List.append_cancel_left eq)).1
      omega
    · next q' r' k x' =>
      have same := binder_position some_ (by simp) name
      rw [same, List.length_append, List.length_singleton] at odd
      omega
    · have word := RootTypes.after_word reads hf at_ x binds
      unfold countedCaptures hiddenName at name
      rcases List.mem_cons.1 name with name | name
      · refine word.1 ?_
        rw [RootTypes.binder_name name]
        decide
      · refine word.1 ?_
        rw [RootTypes.binder_name (List.mem_singleton.1 name)]
        decide

omit reads hf in
/-- Nor is it one of those a statement makes for its block. -/
theorem bound_apart (stands : stmtAt f.body pos = some s) {t : Tree} (mem : z ∈ (boundIn t k (pos ++ [k])).map (·.2)) :
    ∀ q, z ∉ own f q := by
  intro q own_
  unfold own at own_
  cases at_ : stmtAt f.body q with
  | none =>
    rw [at_] at own_
    cases own_
  | some t' =>
    rw [at_] at own_
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 own_
    obtain ⟨e, there, name⟩ := List.mem_map.1 mem
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 there
    have odd := stmtAt_length _ _ _ at_
    have odd' := stmtAt_length _ _ _ stands
    have same := binder_position (by simp) (fun e => by
      rw [e] at odd
      cases odd) (show binderName y (pos ++ [k]) = binderName x q from name)
    rw [← same, List.length_append, List.length_singleton] at odd
    omega

theorem captured_apart {t : Tree} (mem : z ∈ captured t pos) : ∀ q, z ∉ own f q := by
  intro q own_
  unfold own at own_
  cases at_ : stmtAt f.body q with
  | none =>
    rw [at_] at own_
    cases own_
  | some t' =>
    rw [at_] at own_
    obtain ⟨x, binds, rfl⟩ := List.mem_map.1 own_
    have word := RootTypes.after_word reads hf at_ x binds
    unfold captured at mem
    split at mem
    · unfold countedCaptures hiddenName at mem
      rcases List.mem_cons.1 mem with name | name
      · refine word.1 ?_
        rw [RootTypes.binder_name name]
        decide
      · refine word.1 ?_
        rw [RootTypes.binder_name (List.mem_singleton.1 name)]
        decide
    · cases mem

end Names

/-- What is in scope at the start of a block is in scope before each statement
in it. -/
theorem inside_before {r : SPos} (odd : q.length % 2 = 1) (some_ : r ≠ []) (stands : stmtAt f.body (q ++ k :: r) = some s)
    (mem : z ∈ before f (q ++ [k]) 0) : z ∈ rootsBefore f (q ++ k :: r) := by
  obtain ⟨ss, block⟩ := under_block q f.body k r s odd stands
  cases r with
  | nil => exact absurd rfl some_
  | cons j rest =>
    have here := before_mono block (Nat.zero_le j) mem
    have shape : q ++ k :: j :: rest = q ++ [k] ++ [j] ++ rest := by simp
    rw [shape] at stands ⊢
    refine before_under rest ?_ stands z here
    simp only [List.length_append, List.length_singleton]
    omega

/-! ## A root that is not owed a join -/

/-- The root is in scope before the statement at `pos`, and is no starting call's
result whose join is owed there. -/
def Based (f : SourceFn) (z : String) (pos : SPos) : Prop :=
  z ∈ rootsBefore f pos ∧ ∀ x, Owed f.body pos 0 x → z ∉ own f x

/-- The root is in scope at a point, not bound by the statement there but where
the point is of a join, and is no starting call's result whose join is owed
there. -/
def Settled (f : SourceFn) (z : String) (pos : SPos) (phase : Nat) : Prop :=
  z ∈ leavingScope f pos phase ∧ (phase = 5 ∨ phase = 6 ∨ z ∉ own f pos) ∧
    ∀ x, Owed f.body pos phase x → z ∉ own f x

theorem follow_settled {a : Arrival} (stands : stmtAt f.body q = some s) (h : followingWith f.body q = some a)
    (at_ : Settled f z a.1.1 a.1.2) : (z ∈ own f q ∧ spawnBinding? s = none) ∨ Based f z q := by
  obtain ⟨mem, _, owes⟩ := at_
  cases start : spawnBinding? s with
  | none =>
    have owes' : ∀ x, Owed f.body q 0 x → z ∉ own f x := fun x h' =>
      owes x ((following_owed stands h).2 ((after_other stands start).2 h'))
    exact (following_scope stands h mem).imp (⟨·, rfl⟩) (⟨·, owes'⟩)
  | some r =>
    have owes' : ∀ x, Owed f.body q 0 x ∨ x = q → z ∉ own f x := fun x h' =>
      owes x ((following_owed stands h).2 ((after_start stands start).2 h'))
    rcases following_scope stands h mem with mine | before_
    · exact absurd mine (owes' q (.inr rfl))
    · exact .inr ⟨before_, fun x h => owes' x (.inl h)⟩

theorem enter_settled {a : Arrival} (stands : stmtAt f.body q = some s) (h : enterWith f.body q k = some a)
    (at_ : Settled f z a.1.1 a.1.2) :
    k < (blocksOf s).length ∧ (z ∈ (boundIn s k (q ++ [k])).map (·.2) ∨ z ∈ captured s q ∨ Based f z q) := by
  obtain ⟨mem, _, owes⟩ := at_
  obtain ⟨lt, from_⟩ := enter_scope stands h mem
  exact ⟨lt, from_.imp_right (Or.imp_right (⟨·, fun x h' => owes x ((enter_owed stands h).2 h')⟩))⟩

/-! ## The scope at a statement's later points -/

theorem leaving_inner {phase : Nat} {a : SPos} (around : atomicAround f.body pos = some a)
    (stands : stmtAt f.body a = some s) (is : [4, 9, 12, 13, 14].contains phase = true) :
    leavingScope f pos phase = scopeOfPoint f a (if phase = 12 ∨ phase = 13 then 2 else 0) := by
  obtain ⟨i, info, _, here, header, _⟩ := info_at stands
  have low : phase = 4 ∨ phase = 9 ∨ phase = 12 ∨ phase = 13 ∨ phase = 14 := by
    simpa using is
  unfold leavingScope
  rw [ite_eq_right (by rcases low with rfl | rfl | rfl | rfl | rfl <;> decide)]
  unfold pointScopeBy
  rw [ite_eq_right (by unfold leavePhase; omega), is, ite_eq_left rfl, around]
  dsimp only
  rw [info]
  rcases low with rfl | rfl | rfl | rfl | rfl
  · exact here
  · exact here
  · exact header
  · exact header
  · exact here

/-- Of the points where a return or a delivery leaves an atomic block, or the
activation ends, what is in scope at any is in scope before the statement. -/
theorem end_before {phase : Nat} (stands : stmtAt f.body pos = some s0) (plain : s0.stmt.prod ≠ "for_stmt")
    (still : s0.stmt.prod ≠ "atomic_stmt") (is : [4, 9, 12, 13, 14].contains phase = true)
    (mem : z ∈ leavingScope f pos phase) : z ∈ own f pos ∨ z ∈ rootsBefore f pos := by
  cases around : atomicAround f.body pos with
  | none =>
    have low : phase = 4 ∨ phase = 9 ∨ phase = 12 ∨ phase = 13 ∨ phase = 14 := by simpa using is
    rw [mem_phase stands (by omega) (by omega) (by omega) (by omega) (.inr around), ite_eq_left (by omega)] at mem
    rcases mem_header stands mem with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h plain
    · exact absurd h still
  | some a =>
    obtain ⟨prod, c, ne, shape⟩ := atomicAround_shape stands around
    obtain ⟨t, at_, kind⟩ := Option.map_eq_some_iff.1 prod
    rw [leaving_inner around at_ is] at mem
    have odd := stmtAt_length _ _ _ at_
    have none_ : z ∉ own f a := by
      rw [own_none at_ (by rw [kind]; decide)]
      exact List.not_mem_nil
    refine .inr ?_
    rw [shape] at stands ⊢
    have outer : z ∈ rootsBefore f a → z ∈ rootsBefore f (a ++ 0 :: c) := before_under (0 :: c) odd stands z
    split at mem
    · obtain ⟨ss, block⟩ := under_block a f.body 0 c s0 odd stands
      rw [blockAt_snoc, at_] at block
      exact inside_before odd ne stands ((header_inside at_ (.inr kind) block).1 mem)
    · exact outer ((mem_here at_ mem).resolve_left none_)

/-- What is in scope where the activation ends is in scope where the statement
leaves its atomic block. -/
theorem end_outward {phase phase' : Nat} (stands : stmtAt f.body pos = some s0)
    (is : [4, 9, 12, 13, 14].contains phase = true) (is' : [4, 9, 12, 13, 14].contains phase' = true)
    (out : phase' = 12 ∨ phase' = 13 ∨ phase = 4 ∨ phase = 9 ∨ phase = 14)
    (mem : z ∈ leavingScope f pos phase) : z ∈ leavingScope f pos phase' := by
  have low : phase = 4 ∨ phase = 9 ∨ phase = 12 ∨ phase = 13 ∨ phase = 14 := by simpa using is
  have low' : phase' = 4 ∨ phase' = 9 ∨ phase' = 12 ∨ phase' = 13 ∨ phase' = 14 := by simpa using is'
  cases around : atomicAround f.body pos with
  | none =>
    rw [mem_phase stands (by omega) (by omega) (by omega) (by omega) (.inr around), ite_eq_left (by omega)] at mem ⊢
    exact mem
  | some a =>
    obtain ⟨prod, _⟩ := atomicAround_shape stands around
    obtain ⟨t, at_, kind⟩ := Option.map_eq_some_iff.1 prod
    have none_ : z ∉ own f a := by
      rw [own_none at_ (by rw [kind]; decide)]
      exact List.not_mem_nil
    rw [leaving_inner around at_ is] at mem
    rw [leaving_inner around at_ is']
    by_cases first : phase = 12 ∨ phase = 13
    · rw [ite_eq_left first] at mem
      rw [ite_eq_left (by omega)]
      exact mem
    · rw [ite_eq_right first] at mem
      exact here_mem ((mem_here at_ mem).resolve_left none_)

theorem owed_same {phase phase' : Nat} (five : phase ≠ 5) (six : phase ≠ 6) (five' : phase' ≠ 5) (six' : phase' ≠ 6)
    (owes : ∀ x, Owed f.body pos phase x → z ∉ own f x) : ∀ x, Owed f.body pos phase' x → z ∉ own f x := fun x h =>
  owes x ((owed_plain five six).2 ((owed_plain five' six').1 h))

/-- What is in scope where a test goes on, past what it binds. -/
theorem mem_test {phase : Nat} (stands : stmtAt f.body pos = some s0) (bare : s0.stmt.stmt = s0.stmt)
    (high : 20 ≤ phase) (loop : s0.stmt.prod ≠ "for_stmt") (h : z ∈ rootsBefore f pos ∨
      z ∈ (boundIn s0.stmt (phase - 20) (pos ++ [phase - 20])).map (·.2)) :
    z ∈ leavingScope f pos phase := by
  obtain ⟨i, info, stmt, here, _⟩ := info_at stands
  unfold leavingScope
  rw [ite_eq_right (by simp; omega)]
  unfold pointScopeBy
  rw [ite_eq_left (by unfold leavePhase; omega), info]
  dsimp only
  rw [stmt, ite_eq_right (by simpa using loop)]
  rcases h with h | h
  · refine List.mem_append_right _ ?_
    rw [here]
    have drops : scopeOfPoint f pos 0 = (bindsAfter s0).reverse.map (binderName · pos) ++ rootsBefore f pos := by
      unfold scopeOfPoint
      rw [stands]
      simp only [show decide ((0 : Nat) ≥ 2) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [drops]
    have same : (bindsAfter s0.stmt).length = (bindsAfter s0).length := by
      unfold bindsAfter
      rw [bare]
    rw [same]
    split
    · rw [List.drop_append_of_le_length (by simp)]
      exact List.mem_append_right _ h
    · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h

/-- A root that is based at a statement is settled at the statement's points,
where these are not of a join, or of a block or an activation it leaves. -/
theorem based_settled {phase : Nat} (stands : stmtAt f.body pos = some s0) (bare : s0.stmt.stmt = s0.stmt)
    (no : z ∉ own f pos) (five : phase ≠ 5) (six : phase ≠ 6)
    (stays : [4, 9, 12, 13, 14].contains phase = false ∨ atomicAround f.body pos = none) (h : Based f z pos) :
    Settled f z pos phase := by
  refine ⟨?_, .inr (.inr no), owed_same (by decide) (by decide) five six h.2⟩
  by_cases zero : phase = 0
  · rw [zero]
    exact mem_start stands bare h.1 no
  by_cases high : 20 ≤ phase
  · by_cases loop : s0.stmt.prod = "for_stmt"
    · obtain ⟨i, info, stmt, _, header, _⟩ := info_at stands
      unfold leavingScope
      rw [ite_eq_right (by simpa using zero)]
      unfold pointScopeBy
      rw [ite_eq_left (by unfold leavePhase; omega), info]
      dsimp only
      rw [stmt, ite_eq_left (by simpa using loop), header]
      exact here_mem h.1
    · exact mem_test stands bare high loop (.inl h.1)
  · rw [mem_phase stands (by omega) zero five six stays]
    split <;> exact here_mem h.1

end Kernel.DescribeProof.Scope
