module

public import Whitefoot.Statements

/-!
# Happens-before is a strict partial order (EXEC-4)

`hb` computes happens-before in one forward pass over the trace
(`reachFrom`). `hb_iff_transGen` proves that the pass computes exactly the
transitive closure of the five orders (`direct`), which is how EXEC-4 defines
happens-before: the model is faithful to that definition.
`happensBeforeStrict`, the statement of `Statements.lean`, follows from it.
-/

@[expose] public section


namespace Kernel

/-- One of the five orders relates two events of the trace, the earlier
first. -/
theorem direct_lt {t : Array Event} {i j : Nat} (h : direct t i j = true) :
    i < j ∧ j < t.size := by
  unfold direct at h
  cases hi : t[i]? with
  | none => simp [hi] at h
  | some a =>
    cases hj : t[j]? with
    | none => simp [hi, hj] at h
    | some b =>
      simp only [hi, hj, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hj
      exact ⟨h.1, hlt⟩

/-- A chain of the five orders also runs forward in the trace. -/
theorem transGen_lt {t : Array Event} {i j : Nat}
    (h : Relation.TransGen (fun a b => direct t a b = true) i j) : i < j ∧ j < t.size := by
  induction h with
  | single h => exact direct_lt h
  | tail _ h ih =>
    obtain ⟨h1, _⟩ := ih
    obtain ⟨h3, h4⟩ := direct_lt h
    exact ⟨Nat.lt_trans h1 h3, h4⟩

/-- The last link of a chain of the five orders. -/
theorem transGen_last {t : Array Event} {i j : Nat}
    (h : Relation.TransGen (fun a b => direct t a b = true) i j) :
    direct t i j = true ∨
      ∃ k, Relation.TransGen (fun a b => direct t a b = true) i k ∧ direct t k j = true := by
  cases h with
  | single h => exact Or.inl h
  | tail h1 h2 => exact Or.inr ⟨_, h1, h2⟩

/-- A loop over `[a:b]` is the loop over the list of its indices. -/
theorem forIn_range {β : Type} (a b : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    forIn [a:b] init f = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

/-- A loop whose body sets a flag when `p` holds of the index ends with the
flag set exactly when it started set or `p` holds of some index. -/
theorem forIn_flag (p : Nat → Bool) (G : Nat → Bool → Id (ForInStep Bool))
    (hG : ∀ k h, G k h = if p k = true then pure (ForInStep.yield true) else pure (ForInStep.yield h)) :
    ∀ (l : List Nat) (h : Bool), Id.run (forIn l h G) = (h || l.any p) := by
  intro l
  induction l with
  | nil => intro h; cases h <;> rfl
  | cons k l ih =>
    intro h
    rw [List.forIn_cons, hG, List.any_cons]
    cases hp : p k <;> cases h <;> simp [ih]

/-- The state of `reachFrom t i` once its pass has reached index `m`: entry
`k` is `true` exactly when `k` is below `m` and a chain of the five orders
leads from `i` to `k`. -/
def ReachUpTo (t : Array Event) (i m : Nat) (r : Array Bool) : Prop :=
  r.size = t.size ∧
    ∀ k, r[k]! = true ↔ k < m ∧ Relation.TransGen (fun a b => direct t a b = true) i k

/-- One step of the pass of `reachFrom` at index `s`: the entry it sets says
whether a chain leads from `i` to `s`. -/
theorem reachUpTo_step (t : Array Event) (i s : Nat) (r : Array Bool)
    (G : Nat → Bool → Id (ForInStep Bool))
    (hG : ∀ k h, G k h =
      if (r[k]! && direct t k s) = true then pure (ForInStep.yield true) else pure (ForInStep.yield h))
    (hs : s < t.size) (hr : ReachUpTo t i s r) :
    ReachUpTo t i (s + 1) (r.set! s (Id.run (forIn [i + 1:s] (direct t i s) G))) := by
  obtain ⟨hsize, hget⟩ := hr
  refine ⟨by rw [Array.size_set!, hsize], fun k => ?_⟩
  by_cases hk : k = s
  · rw [hk, Array.getElem!_set!_self r s _ (by omega), forIn_range,
      forIn_flag (fun k => r[k]! && direct t k s) G hG]
    have e : (s < s + 1 ∧ Relation.TransGen (fun a b => direct t a b = true) i s) ↔
        Relation.TransGen (fun a b => direct t a b = true) i s :=
      ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_self s, h⟩⟩
    rw [e, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (h | ⟨k, hmem, hk⟩)
      · exact .single h
      · simp only [Bool.and_eq_true] at hk
        exact .tail ((hget k).1 hk.1).2 hk.2
    · intro h
      rcases transGen_last h with h | ⟨k, hik, hks⟩
      · exact Or.inl h
      · refine Or.inr ⟨k, ?_, ?_⟩
        · rw [List.mem_range'_1]
          have h1 := (transGen_lt hik).1
          have h2 := (direct_lt hks).1
          exact ⟨by omega, by omega⟩
        · simp only [Bool.and_eq_true]
          exact ⟨(hget k).2 ⟨(direct_lt hks).1, hik⟩, hks⟩
  · rw [Array.getElem!_set!_ne r s k _ (Ne.symm hk), hget]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

/-- The pass of `reachFrom` over indices `s` to `s + n - 1`, from a state
that is right up to `s`, ends in a state that is right up to `s + n`. -/
theorem reachUpTo_loop (t : Array Event) (i : Nat)
    (F : Nat → Array Bool → Id (ForInStep (Array Bool)))
    (hF : ∀ j r, ∃ G : Nat → Bool → Id (ForInStep Bool),
      (∀ k h, G k h =
        if (r[k]! && direct t k j) = true then pure (ForInStep.yield true) else pure (ForInStep.yield h)) ∧
      F j r = pure (ForInStep.yield (r.set! j (Id.run (forIn [i + 1:j] (direct t i j) G))))) :
    ∀ (n s : Nat) (r : Array Bool), (s + n ≤ t.size ∨ n = 0) → ReachUpTo t i s r →
      ReachUpTo t i (s + n) (Id.run (forIn (List.range' s n) r F)) := by
  intro n
  induction n with
  | zero => intro s r _ hr; exact hr
  | succ n ih =>
    intro s r hn hr
    obtain ⟨G, hG, hFeq⟩ := hF s r
    have hs : s < t.size := by omega
    rw [List.range'_succ, List.forIn_cons, hFeq]
    have h := ih (s + 1) _ (by omega) (reachUpTo_step t i s r G hG hs hr)
    rw [show s + (n + 1) = s + 1 + n by omega]
    first
    | exact h
    | (simp only [pure_bind]; exact h)

/-- The initial state of the pass of `reachFrom t i`, all `false`, is right
up to `i + 1`: no chain leads from `i` to an index at or below it. -/
theorem reachUpTo_start (t : Array Event) (i : Nat) :
    ReachUpTo t i (i + 1) (List.replicate t.size false).toArray := by
  refine ⟨by simp, fun k => ?_⟩
  have hf : ((List.replicate t.size false).toArray)[k]! = false := by
    by_cases hk : k < t.size
    · rw [getElem!_pos (List.replicate t.size false).toArray k (by simpa using hk)]
      simp
    · rw [getElem!_neg (List.replicate t.size false).toArray k (by simpa using hk)]
      rfl
  rw [hf]
  constructor
  · intro h; cases h
  · rintro ⟨h1, h2⟩
    have := (transGen_lt h2).1
    omega

/-- The pass of `reachFrom t i` marks event `j` exactly when a chain of the
five orders leads from `i` to `j`. -/
theorem reachFrom_iff (t : Array Event) (i j : Nat) :
    (reachFrom t i)[j]! = true ↔ Relation.TransGen (fun a b => direct t a b = true) i j := by
  have key : ReachUpTo t i (i + 1 + (t.size - (i + 1))) (reachFrom t i) := by
    unfold reachFrom
    -- Inline the definition's `have` bindings, which keep the loop from
    -- being a closed term `rw` can find, and drop the final `pure`.
    simp only [bind_pure]
    try rw [show ∀ x : Id (Array Bool), (x >>= fun s => pure s) = x from fun _ => rfl]
    rw [forIn_range]
    refine reachUpTo_loop t i _ ?_ (t.size - (i + 1)) (i + 1) _ (by omega) (reachUpTo_start t i)
    intro j r
    first
    | exact ⟨_, fun k h => rfl, rfl⟩
    | (refine ⟨_, fun k h => ?_, rfl⟩; rfl)
  rw [key.2 j]
  exact ⟨fun h => h.2, fun h => ⟨by have := (transGen_lt h).2; omega, h⟩⟩

/-- `hb` is the transitive closure of the five orders [EXEC-4]: the one
forward pass of `reachFrom` computes exactly the relation EXEC-4 defines. -/
theorem hb_iff_transGen (t : Array Event) (i j : Nat) :
    hb t i j = true ↔ Relation.TransGen (fun a b => direct t a b = true) i j := by
  unfold hb
  rw [Bool.and_eq_true, decide_eq_true_eq, reachFrom_iff]
  exact ⟨fun h => h.2, fun h => ⟨(transGen_lt h).1, h⟩⟩

/-- EXEC-4: happens-before is a strict partial order on the events of a
trace. -/
theorem happensBeforeStrict : HappensBeforeStrict := by
  intro t i j k
  refine ⟨fun h => ?_, fun hij hjk => ?_⟩
  · unfold HappensBefore hb at h
    simp at h
  · exact (hb_iff_transGen t i k).2
      (((hb_iff_transGen t i j).1 hij).trans ((hb_iff_transGen t j k).1 hjk))

end Kernel
